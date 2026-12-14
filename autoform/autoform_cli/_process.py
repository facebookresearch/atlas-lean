"""Give a Lean child a clean environment, find the processes carrying a token the caller set, and check whether a
dedicated POSIX process group still has live members.

autoform_cli.lean_probe loads this file by path, from beside itself, so it
imports only the standard library and psutil.
"""

from __future__ import annotations

import errno
import os
from typing import Any


def _process_group_exists(process_group_id: int) -> bool:
    try:
        os.killpg(process_group_id, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    except OSError as error:
        if error.errno == errno.ESRCH:
            return False
        if error.errno == errno.EPERM:
            return True
        raise RuntimeError("failed to inspect the Lean process group") from error
    return True


def process_group_has_live_members(process_group_id: int) -> bool:
    """Treat an all-zombie process group as terminated after SIGKILL."""
    if not _process_group_exists(process_group_id):
        return False

    import psutil

    for candidate in psutil.process_iter(["pid", "status"]):
        try:
            if os.getpgid(candidate.info["pid"]) != process_group_id:
                continue
            if candidate.info["status"] != psutil.STATUS_ZOMBIE:
                return True
        except (ProcessLookupError, PermissionError, psutil.Error):
            continue
    # Darwin may report EPERM for killpg(pgid, 0) after the final member exits.
    # psutil is the authoritative membership check for this same-user group.
    return False


def inherit_clean_env() -> dict[str, str]:
    """Return a copy of the current environment without PYTHONPATH noise."""
    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    return env


def processes_with_token(name: str, token: str) -> list[Any]:
    """Return the processes whose environment sets ``name`` to ``token``.

    A process whose environment cannot be read is left out, so it is never
    signalled: nothing shows that it carries the token. Lean and Lake run as
    the user, who can read their environments; setuid programs the user runs,
    such as ``login``, are unreadable at all times, so counting them would
    fail every close. A process table that cannot be read fails the scan.
    """
    if not token:
        # A missing token would match every process without the variable.
        raise ValueError("a process token must be a nonempty string")
    import psutil

    try:
        pids = psutil.pids()
    except (OSError, psutil.Error) as error:
        raise RuntimeError(f"cannot read the process table to find the processes carrying {name}") from error
    found = []
    for pid in pids:
        if pid == os.getpid():
            continue
        try:
            # The handle records the creation time before the environment is
            # read, so it can only name the process that was read or an
            # earlier one, which psutil then refuses to signal.
            candidate = psutil.Process(pid)
            environment = candidate.environ()
        except (psutil.NoSuchProcess, psutil.AccessDenied):
            # Exited or unreadable; a zombie reads as exited or empty.
            continue
        if environment.get(name) == token:
            found.append(candidate)
    return found
