#!/bin/bash
#
# Copyright (C) 2013 Lars Marowsky-Bree <lmb@suse.com>
#
# This program is free software; you can redistribute it and/or
# modify it under the terms of the GNU General Public
# License as published by the Free Software Foundation; either
# version 2 of the License, or (at your option) any later version.
#
# This software is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
# General Public License for more details.
#
# You should have received a copy of the GNU General Public License along
# with this program; if not, write to the Free Software Foundation, Inc.,
# 51 Franklin Street, Fifth Floor, Boston, MA 02110-1301 USA.
#

# TODO:
# - More tests
# - Handle optional, long-running tests better
# - Support for explicitly running a single test
# - Verify output from commands
#   - Normalize uuids and device names so they are diffable
#   - Log to file, instead of syslog is needed
# - How to test watch mode?
# - Can the unit/service file be tested? or at least the wrapper?

: ${SBD_BINARY:="/usr/sbin/sbd"}
: ${SBD_PRELOAD:="libsbdtestbed.so"}
: ${SBD_USE_DM:="yes"}
: ${SBD_TRANSLATE_AIO:="no"}
# mainly meant to use -1 & -4 creation parameters to override default timeouts
: ${SBD_CREATE_PARAMS:=""}
# timestamps prefixing the test-output are rendered with
# SBD_DATESTRING as date-format-string incl. the leading '+'
# (just '+' for no timestamps) and are relative to the epoch in
# SBD_DATE_RELATIVE_NS - by default the start of the run, 0 for
# absolute (UTC) times; the monotonic time actually used is
# derived from it via /proc/uptime into SBD_DATE_RELATIVE_CS so
# that the timestamps don't jump when the wall-clock does -
# SBD_DATE_RELATIVE_CS can be passed directly as well to override
# the derivation (centiseconds since boot)
read -r up _ < /proc/uptime
: ${SBD_DATESTRING:="+%M:%S.%N "}
: ${SBD_DATE_RELATIVE_NS:=$(date +%s%N)}
: ${SBD_DATE_RELATIVE_CS:=$(( (${SBD_DATE_RELATIVE_NS} - $(date +%s%N)) / 10000000 + ${up/./} ))}

sbd() {
	LD_PRELOAD=${SBD_PRELOAD} SBD_DEVICE="${SBD_DEVICE}" SBD_PRELOAD_LOG=${SBD_PRELOAD_LOG} SBD_DATE_RELATIVE_CS=${SBD_DATE_RELATIVE_CS} SBD_WATCHDOG_DEV=/dev/watchdog setsid ${SBD_BINARY} -p ${SBD_PIDFILE} "$@"
}

sbd_msg() {
	# the messenger waits for the msgwait from the device-header before
	# returning although the servant picks the message up within about a
	# second - and in a real cluster the fencing would be on its way way
	# earlier, too; SBD_FORCE_TIMING has the -4 below win over the
	# msgwait from the header, limiting the wait to the pickup-time -
	# the other timeouts still come from the header and only the
	# messenger-process is affected anyway, the daemon keeps running on
	# the header-values
	SBD_FORCE_TIMING=yes sbd -4 5 "$@"
}

sbd_wipe_disk() {
	# conv=notrunc so that we zero out the very pages the testbed keeps
	# mlocked while the daemon holds the device-image open - a truncating
	# wipe would drop the pages and re-allocate them without the lock
	dd if=/dev/zero of=$1 count=2048 conv=notrunc 2>/dev/null
}

sbd_setup() {
	trap 'sbd_teardown $?' EXIT
	trap 'sbd_teardown 134' ABRT
	trap 'sbd_teardown 131' QUIT
	trap 'sbd_teardown 143' TERM
	trap 'sbd_teardown 130' INT
	trap "sbd_teardown 1" ERR
	if [[ -d /dev/shm ]]; then
		SBD_IMGPATH=/dev/shm
	else
		SBD_IMGPATH=/tmp
	fi
	for N in $(seq 3) ; do
		F[$N]=$(mktemp ${SBD_IMGPATH}/sbd.device.$N.XXXXXX)
		sbd_wipe_disk ${F[$N]}
		if [[ "${SBD_USE_DM}" == "yes" ]]; then
			R[$N]=$(echo ${F[$N]}|cut -f4 -d.)
			L[$N]=$(losetup -f)
			losetup ${L[$N]} ${F[$N]}
			D[$N]="/dev/mapper/sbd_${N}_${R[$N]}"
			dmsetup create sbd_${N}_${R[$N]} --table "0 2048 linear ${L[$N]} 0"
			dmsetup mknodes sbd_${N}_${R[$N]}
		else
			D[$N]=${F[$N]}
		fi
	done
	if [[ "${SBD_USE_DM}" != "yes" ]]; then
		SBD_DEVICE="${F[1]};${F[2]};${F[3]}"
	fi
	# keep pid- and log-file in memory as well - writes to a busy
	# disk-backed filesystem could be delayed
	SBD_PIDFILE=$(mktemp ${SBD_IMGPATH}/sbd.pidfile.XXXXXX)
	SBD_PRELOAD_LOG=$(mktemp ${SBD_IMGPATH}/sbd.logfile.XXXXXX)
	sbd -d ${D[1]} -2 0 ${SBD_CREATE_PARAMS} create
	WATCHDOG_TIMEOUT=$(LD_PRELOAD=${SBD_PRELOAD} SBD_DEVICE="${D[1]}" ${SBD_BINARY} dump |grep watchdog|cut -f2 -d:)
	MSGWAIT_TIMEOUT=$(LD_PRELOAD=${SBD_PRELOAD} SBD_DEVICE="${D[1]}" ${SBD_BINARY} dump |grep msgwait|cut -f2 -d:)
}

sbd_teardown() {
	# disable traps prior to cleanup to avoid loops
	trap '' EXIT ABRT QUIT TERM INT ERR
	for N in $(seq 3) ; do
		if [[ "${SBD_USE_DM}" == "yes" ]]; then
			dmsetup remove sbd_${N}_${R[$N]}
			losetup -d ${L[$N]}
		fi
		rm -f ${F[$N]}
		sbd_daemon_cleanup
		rm -f ${SBD_PIDFILE}
		rm -f ${SBD_PRELOAD_LOG}
	done
	# now that everything should be clean
	# return to original handlers to terminate
	# as requested
	trap - EXIT ABRT QUIT TERM INT ERR
	if [[ $1 -eq 134 ]]; then
		echo "Received SIGABRT!!!"
		kill -ABRT $$
	elif [[ $1 -eq 131 ]]; then
		echo "Received SIGQUIT!!!"
		kill -QUIT $$
	elif [[ $1 -eq 143 ]]; then
		echo "Received SIGTERM!!!"
		kill -TERM $$
	elif [[ $1 -eq 130 ]]; then
		echo "Received SIGINT!!!"
		kill -INT $$
	else
		exit $1
	fi
}

sbd_dev_fail() {
	if [[ "${SBD_USE_DM}" == "yes" ]]; then
		dmsetup wipe_table sbd_${1}_${R[$1]}
	else
		D[$1]=/tmp/fail123456789
	fi
}

sbd_dev_resume() {
	if [[ "${SBD_USE_DM}" == "yes" ]]; then
		dmsetup suspend sbd_${1}_${R[$1]}
		dmsetup load sbd_${1}_${R[$1]} --table "0 2048 linear ${L[$1]} 0"
		dmsetup resume sbd_${1}_${R[$1]}
	else
		D[$1]=${F[$1]}
	fi
}

sbd_daemon_cleanup() {
	local pid i

	if [[ "${SBD_PRELOAD_LOG}" != "" ]]; then
		# truncate rather than remove - processes still holding
		# it open would keep writing to a removed file
		echo > ${SBD_PRELOAD_LOG}
	fi
	# without a pidfile there is nothing to clean up - and handing
	# a missing file to the commands would only make them bark
	if [[ -e ${SBD_PIDFILE} ]]; then
		pkill -TERM --pidfile ${SBD_PIDFILE} 2>/dev/null
		# wait for the daemon to die rather than sleeping
		# blindly - usually it is gone in a fraction of a second
		pid=""
		read -r pid < ${SBD_PIDFILE}
		for i in $(seq 50); do
			kill -0 "${pid}" 2>/dev/null || break
			sleep 0.1
		done
		# take down the whole process-group as a backstop - the
		# servants may have been reparented once the daemon died
		# and would trigger their timeout-action if left alone
		kill -KILL -- -"${pid}" 2>/dev/null
		# remove rather than truncate - on a leftover empty
		# pidfile the next daemon waits a second before
		# locking it
		rm -f ${SBD_PIDFILE}
	fi
}

_log() {
	local cs up

	read -r up _ < /proc/uptime
	cs=00$(( ${up/./} - ${SBD_DATE_RELATIVE_CS} ))
	TZ=UTC date -d "@${cs::-2}.${cs: -2}" "${SBD_DATESTRING}$*"
}

_ok() {
	_log "-- $*"
	"$@"
	rc=$?
	if [ $rc -ne 0 ]; then
		_log "$* failed with $rc"
		exit $rc
	fi
}

_no() {
	_log "-- $*"
	"$@"
	rc=$?
	if [ $rc -eq 0 ]; then
		_log "$* did NOT fail ($rc)"
		exit $rc
	fi
	return 0
}

_log_check_failed() {
	# the test still counts as failed, but before dumping the log give
	# whatever might just be late a grace-time to show up - so a timing
	# issue can be told apart from the expected not happening at all
	local grace=$(( ${MSGWAIT_TIMEOUT} + ${WATCHDOG_TIMEOUT} * 2 ))

	_log "--> here we started grace-check" >> ${SBD_PRELOAD_LOG}
	_log "$1"
	_log "watch the log for another ${grace} seconds ..."
	sleep ${grace}
	cat ${SBD_PRELOAD_LOG}
	sbd_daemon_cleanup
	exit 1
}

_in_log() {
	grep "$@" ${SBD_PRELOAD_LOG} >/dev/null
	if [ $? -ne 0 ]; then
		_log_check_failed "didn't find '$*' in log"
	fi
}

_wait_in_log() {
	# wait up to $1 seconds for $2... to show up in the testbed-log -
	# the servants poll the device-images only about once a second, so
	# a fixed interval before checking is a race under load
	# deadlines are based on monotonic time - wall-clock time may
	# jump e.g. when ntpd steps the clock on a CI-machine
	local timeout=$1
	local up deadline checks c cs stamps
	shift

	read -r up _ < /proc/uptime
	deadline=$(( ${up/./} + ${timeout} * 100 ))
	while ! grep "$@" ${SBD_PRELOAD_LOG} >/dev/null 2>&1; do
		# collect when the checks actually ran - under load the
		# loop might not get scheduled when it should
		read -r up _ < /proc/uptime
		checks="${checks} ${up/./}"
		if [[ ${up/./} -ge ${deadline} ]]; then
			stamps=""
			for c in ${checks}; do
				cs=00$(( c - ${SBD_DATE_RELATIVE_CS} ))
				stamps="${stamps}$(TZ=UTC date -d "@${cs::-2}.${cs: -2}" "${SBD_DATESTRING}")"
			done
			_log_check_failed "didn't find '$*' in log within ${timeout}s - checks ran at:${stamps}"
		fi
		sleep 0.5
	done
}

test_1() {
	_log "Creating three devices"
	_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -2 0 ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} dump
}

test_2() {
	_log "Basic functionality"
	for S in `seq 2` ; do
		_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} allocate "test-$S"
	done
	_ok sbd_msg -d ${D[1]} -d ${D[2]} -d ${D[3]} -n test-1 message test-2 reset
	_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} list
}

test_3() {
	_log "Start mode (expected not to start, because reset was written in test_2)"
	_no sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -n test-2 -Z -Z -Z -S 1 watch
}

test_4() {
	_log "Deliver message with 1 failure"
	sbd_dev_fail 1
	_no sbd -d ${D[1]} -n test-1 message test-2 exit
	_no sbd -d ${D[1]} -d ${D[2]} -n test-1 message test-2 exit
	_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -n test-1 message test-2 exit
	sbd_dev_resume 1

}

test_5() {
	_log "Deliver message with 2 failures"
	sbd_dev_fail 1
	sbd_dev_fail 2
	_no sbd -d ${D[1]} -d ${D[2]} -n test-1 message test-2 exit
	_no sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -n test-1 message test-2 exit
	sbd_dev_resume 1
	sbd_dev_resume 2

}

test_6() {
	_log "Deliver message with 3 failures"
	sbd_dev_fail 1
	sbd_dev_fail 2
	sbd_dev_fail 3
	_no sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -n test-1 message test-2 exit
	sbd_dev_resume 1
	sbd_dev_resume 2
	sbd_dev_resume 3
}

test_101() {
	_log "Creating one device"
	_ok sbd -d ${D[1]} -2 0 ${SBD_CREATE_PARAMS} create
}

test_102() {
	_log "Creating two devices"
	_ok sbd -d ${D[1]} -d ${D[2]} -2 0 ${SBD_CREATE_PARAMS} create
}

test_7() {
	_log "Allocate all slots plus 1"
	_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -2 0 ${SBD_CREATE_PARAMS} create
	for S in `seq 255` ; do
		_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} allocate "test-$S"
	done
	_no sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} allocate "test-256"
}

test_8() {
	_log "Non-existent device path"
	_no sbd -d /dev/kfdifdifdfdlfd ${SBD_CREATE_PARAMS} create 2>/dev/null
}

test_9() {
	_log "Basic sbd invocation"
	_no sbd
	_ok sbd -h
}

test_watchdog() {
	_log "Basic watchdog test"
	echo > ${SBD_PRELOAD_LOG}
	sbd test-watchdog < /dev/null
	_in_log "watchdog fired"
}

test_stall_inquisitor() {
	_log "Stall inquisitor test"
	sbd_daemon_cleanup
	# 'sbd watch' only returns successfully once the servants are up,
	# have completed a first cycle and the watchdog is armed
	_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -n test-1 watch
	_log "daemon is up"
	_ok kill -0 "$(cat ${SBD_PIDFILE})"
	kill -STOP "$(cat ${SBD_PIDFILE})"
	# the watchdog-firing comes from the testbed's watchdog-child - a
	# separate process - so it happens while the inquisitor is stopped
	# and can be waited for, bailing out as soon as it fires; the
	# daemon is deliberately not resumed afterwards: once it fired
	# the watchdog-child has taken down the whole process-group, and
	# if it is only late the stopped daemon keeps the reason to
	# trigger alive, so that the grace-time before the failed
	# log-check dumps the log can still catch it - eventually the
	# cleanup takes down the stopped daemon
	_wait_in_log $((${WATCHDOG_TIMEOUT} * 2)) "watchdog fired"
}

test_wipe_slots1() {
	_log "Wipe slots test (with watchdog)"
	sbd_daemon_cleanup
	_ok sbd -d ${D[1]} -n test-1 watch
	_log "daemon is up"
	sbd_wipe_disk ${D[1]}
	_log "disk is wiped"
	_wait_in_log $((${MSGWAIT_TIMEOUT} + ${WATCHDOG_TIMEOUT} * 2)) "watchdog fired"
}

test_wipe_slots2() {
	_log "Wipe slots test (without watchdog)"
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_wipe_disk ${D[1]}
	_log "disk is wiped"
	_wait_in_log $((${MSGWAIT_TIMEOUT} + ${WATCHDOG_TIMEOUT} * 2)) "sysrq-trigger ('b')"
	_in_log "reboot (reboot)"
}

test_wipe_majority() {
	_log "Wipe disks until majority is lost test"
	sbd_daemon_cleanup
	sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_wipe_disk ${D[1]}
	_log "first disk is wiped"
	# losing a single disk out of three must leave the node alone -
	# nothing to wait for in the log, the point is that nothing happens
	sleep $((${WATCHDOG_TIMEOUT} * 2))
	_ok kill -0 "$(cat ${SBD_PIDFILE})"
	_log "daemon is still alive"
	sbd_wipe_disk ${D[2]}
	_log "second disk is wiped - majority is lost"
	_wait_in_log $((${MSGWAIT_TIMEOUT} + ${WATCHDOG_TIMEOUT} * 2)) "sysrq-trigger ('b')"
	_in_log "reboot (reboot)"
}

test_message1() {
	_log "Message test (reset)"
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_msg -d ${D[1]} message test-1 reset
	_log "message sent - delivery time passed"
	_wait_in_log 5 "sysrq-trigger ('b')"
	_in_log "reboot (reboot)"
}

test_message2() {
	_log "Message test (off)"
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_msg -d ${D[1]} message test-1 off
	_log "message sent - delivery time passed"
	_wait_in_log 5 "sysrq-trigger ('o')"
	_in_log "reboot (poweroff)"
}

test_message3() {
	_log "Message test (crashdump)"
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_msg -d ${D[1]} message test-1 crashdump
	_log "message sent - delivery time passed"
	_wait_in_log 5 "sysrq-trigger ('c')"
}

test_message_disks() {
	_log "Message test on each of three disks"
	# a single creation upfront does - the leftover fencing-message
	# of an iteration is wiped by the servants on first start
	# (startmode always, the default)
	sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} ${SBD_CREATE_PARAMS} create
	for N in 1 2 3; do
		sbd_daemon_cleanup
		_ok sbd -d ${D[1]} -d ${D[2]} -d ${D[3]} -w /dev/null -n test-1 watch
		_log "daemon is up"
		sbd_msg -d ${D[$N]} message test-1 reset
		_log "message sent on disk ${N} - delivery time passed"
		_wait_in_log 5 "sysrq-trigger ('b')"
		_in_log "reboot (reboot)"
	done
}

test_timeout_action1() {
	_log "Timeout action test (off)"
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	SBD_TIMEOUT_ACTION=off _ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_wipe_disk ${D[1]}
	_log "disk is wiped"
	_wait_in_log $((${MSGWAIT_TIMEOUT} + ${WATCHDOG_TIMEOUT} * 2)) "sysrq-trigger ('o')"
	_in_log "reboot (poweroff)"
}

test_timeout_action2() {
	_log "Timeout action test (crashdump)"
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	SBD_TIMEOUT_ACTION=crashdump _ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_wipe_disk ${D[1]}
	_log "disk is wiped"
	_wait_in_log $((${MSGWAIT_TIMEOUT} + ${WATCHDOG_TIMEOUT} * 2)) "sysrq-trigger ('c')"
}

test_startmode() {
	_log "Startmode test (clean vs. always)"
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} allocate test-1
	_ok sbd_msg -d ${D[1]} message test-1 reset
	# with the fencing message left in the slot of the local node
	# and startmode clean the daemon has to refuse to start
	SBD_STARTMODE=clean _no sbd -d ${D[1]} -w /dev/null -n test-1 watch
	# with startmode always it comes up regardless, wipes the
	# message and stays alive
	SBD_STARTMODE=always _ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	# nothing to wait for in the log - the point is that nothing happens
	sleep $((${WATCHDOG_TIMEOUT} * 2))
	_ok kill -0 "$(cat ${SBD_PIDFILE})"
	_log "daemon is still alive"
}

test_failtest() {
	_log "Deliberately failing test"
	# the stamps are relative to the start of the test-run rather
	# than to the start of the daemon - the wait makes it easy to
	# tell apart in the output on failure
	sleep 10
	sbd_daemon_cleanup
	sbd -d ${D[1]} ${SBD_CREATE_PARAMS} create
	_ok sbd -d ${D[1]} -w /dev/null -n test-1 watch
	_log "daemon is up"
	sbd_msg -d ${D[1]} message test-1 reset
	_log "message sent - delivery time passed"
	_wait_in_log 5 "this is never in the log"
}

if [[ "${SBD_PRELOAD}" != "" ]]; then
	SBD_DAEMON_TESTS="watchdog stall_inquisitor wipe_slots1 wipe_slots2 wipe_majority message1 message2 message3 message_disks timeout_action1 timeout_action2 startmode"
fi
: ${SBD_RUN_TESTS:="101 102 $(seq -s ' ' 9) ${SBD_DAEMON_TESTS}"}

echo "SBD_BINARY = \"${SBD_BINARY}\""
echo "SBD_PRELOAD = \"${SBD_PRELOAD}\""
echo "SBD_USE_DM = \"${SBD_USE_DM}\""
echo "SBD_TRANSLATE_AIO = \"${SBD_TRANSLATE_AIO}\""
echo "SBD_CREATE_PARAMS = \"${SBD_CREATE_PARAMS}\""
echo "SBD_RUN_TESTS = \"${SBD_RUN_TESTS}\""
echo "SBD_DATESTRING = \"${SBD_DATESTRING}\""
echo "SBD_DATE_RELATIVE_NS = \"${SBD_DATE_RELATIVE_NS}\""
echo "SBD_DATE_RELATIVE_CS = \"${SBD_DATE_RELATIVE_CS}\""

sbd_setup

echo "running sbd-tests with WATCHDOG_TIMEOUT=${WATCHDOG_TIMEOUT}s MSGWAIT_TIMEOUT=${MSGWAIT_TIMEOUT}s"

sep='----------------------------------------------------------------'
failed=0
for T in ${SBD_RUN_TESTS}; do
	_log "------ test_${T} ${sep:13+${#T}}"
	if ! test_$T ; then
		# actually tests should exit on failure
		# just for the case one should come back
		_log "FAILURE: Test $T"
		failed=1
		break
	fi
	_log "SUCCESS: Test $T"
done

if [ ${failed} -eq 0 ]; then
	echo "SUCCESS: All tests completed"
fi
exit ${failed}

