"""Confining what runs a change's own code: the build, the statement probe and the profile's commands.

An environment without credentials is not enough on its own. A program that
runs as the operator can read an absolute path, find the account's home through
``getpwuid`` and look for an agent's socket in the temporary directory, so the
checks need a boundary rather than a tidy environment. This module makes one
from whatever the machine has: Linux user and mount namespaces through
``unshare``, the mechanism exercised end to end, else ``bwrap`` (bubblewrap)
where namespaces cannot be made without it. The commands then run
with the operator's home, the temporary directory and the session's runtime
directory replaced by empty ones, with the worktree, the scratch and Lean's
toolchain bound back (the toolchain read-only), and with no network.

Where the machine offers neither, macOS always among them, :func:`mechanism`
returns nothing and the loop refuses to start, a dry run included, unless the
operator passes ``--unconfined-checks`` and ``--unconfined-agent``. That is a
decision for the operator, not a default: without a boundary, a build runs with
everything the account can reach.
"""

from __future__ import annotations

import os
import shlex
import sys
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

from .. import lean_probe

#: What a sandbox hides, beyond the directories a caller names: the home the checks must not see, the
#: temporary directory where agent sockets live, and the session's runtime directory.
RUNTIME_DIR = "/run/user/{uid}"
#: Where the namespace mechanism stages the paths it keeps; hidden from the commands like the rest.
STAGE_ROOT = "/var/tmp"
#: The cgroup tree, hidden like the home: a delegated cgroup's files belong to the operator, and a remount
#: cannot always make that filesystem read-only from inside a user namespace.
CGROUP_ROOT = "/sys/fs/cgroup"
#: Kernel filesystems whose files only the machine's own root may write. Inside the sandbox that root is
#: unmapped and no capability is left, so one of these that cannot be remounted read-only is allowed to stay
#: as it is; any other mount still writable after the read-only walk stops the command before it starts.
ROOT_ONLY_FILESYSTEMS = ("configfs", "efivarfs", "securityfs", "debugfs", "tracefs", "pstore", "bpf", "fusectl",
                         "binfmt_misc")
#: Linux's ``prctl`` option that makes a process the parent of its escaped descendants.
PR_SET_CHILD_SUBREAPER = 36
_PROBED: dict[str, bool] = {}


class SandboxError(RuntimeError):
    pass


def _works(command: Sequence[str]) -> bool:
    """Whether ``command`` (a mechanism running ``true``) runs here. Probed once per process."""

    key = " ".join(command)
    if key not in _PROBED:
        try:
            done = lean_probe.run_command(list(command), timeout=60)
            _PROBED[key] = done.returncode == 0
        except (lean_probe.SkeletonError, OSError):
            _PROBED[key] = False
    return _PROBED[key]


def become_subreaper() -> bool:
    """Make this process the parent of every descendant that outlives its own parent; whether it worked.

    A sandboxed run can leave a process behind: without a process namespace of its own, one that calls
    ``setsid`` and clears the environment escapes both the process group the runner stops and the tag it
    looks for. As a child subreaper, the loop inherits such a process instead of ``init``, so
    :func:`reap_orphans` can stop it before the loop touches anything that process could write.
    """

    try:
        import ctypes

        libc = ctypes.CDLL(None, use_errno=True)
        return libc.prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) == 0
    except Exception:  # noqa: BLE001 - not Linux, or no ctypes: the loop runs on, without this
        return False


def reap_orphans(timeout: float = 5.0, rounds: int = 8) -> list[int]:
    """Stop and reap every process still descended from this one; the process ids that were stopped.

    Called after a sandboxed run and before the loop reads or writes anything that run could reach. A
    process that forks a new generation when it is asked to stop would survive one pass, so this kills
    rather than asks, and looks again until a pass finds nothing left. The loop starts no process of its
    own that outlives a call, so everything found here is something a run left behind.
    """

    try:
        import psutil

        mine = psutil.Process()
    except Exception:  # noqa: BLE001 - psutil is optional here; the path checks still hold
        return []
    stopped: list[int] = []
    for _ in range(rounds):
        try:
            found = mine.children(recursive=True)
        except psutil.Error:  # pragma: no cover - the process table is gone with us
            break
        if not found:
            break
        for process in found:
            try:
                process.kill()  # not terminate: a handler could fork another generation
                stopped.append(process.pid)
            except psutil.Error:
                continue
        psutil.wait_procs(found, timeout=timeout)
    return sorted(set(stopped))


def pid_namespace_works() -> bool:
    """Whether a process namespace here can have a ``/proc`` of its own.

    A container that masks parts of ``/proc`` refuses the mount, and a process namespace whose ``/proc``
    still belongs to another one answers ``/proc/self`` about a different process: Lean's launcher reads
    ``/proc/self/exe`` to find its own installation and then cannot. Where the mount is refused, the
    commands keep the process table they inherit, which names processes and no file of the account's.
    """

    return _works(["unshare", "--user", "--map-root-user", "--mount", "--pid", "--fork", "--",
                   "/bin/sh", "-c", "mount -t proc proc /proc && test -r /proc/self/exe"])


def mechanism() -> str:
    """The confinement this machine offers: ``"unshare"``, ``"bwrap"`` or ``""``.

    The namespace mechanism comes first: it is the one a real Lean build and a project's whole preflight
    have run inside. ``bwrap`` is taken only where that cannot work — a kernel or container that refuses an
    unprivileged user namespace to ``unshare`` but not to a privileged ``bwrap``, or a machine without
    util-linux's ``mount`` and ``setpriv``. macOS has neither, and no other mechanism is trusted there: a
    ``sandbox-exec`` profile written without a way to test it would give assurance it may not deserve.
    Nor is anything offered to root: see :func:`running_as_root`.
    """

    if sys.platform == "darwin" or running_as_root():
        return ""
    # The probe is the whole namespace script, the read-only check included: a machine where some mount
    # stays writable is one where that mechanism refuses every command, so it is not offered at all.
    if all(lean_probe.find_program(name) for name in ("unshare", "mount", "setpriv", "awk")) and _works(
            Sandbox(kind="unshare", hidden=(Path(CGROUP_ROOT),)).wrap(["true"], cwd=Path("/"))):
        return "unshare"
    if lean_probe.find_program("bwrap") and _works(["bwrap", "--ro-bind", "/", "/", "--tmpfs", "/tmp", "--", "true"]):
        return "bwrap"
    return ""


def running_as_root() -> bool:
    """Whether this process runs as the machine's root.

    Both mechanisms map the account running them to the root of a user namespace. From an ordinary account
    that root is the account itself; from root it is the machine's own, which owns the raw devices under
    ``/dev``, the kernel settings under ``/proc/sys`` and the kernel filesystems the read-only check lets
    stay writable, so dropping every capability no longer keeps a command from writing them.
    """

    return hasattr(os, "geteuid") and os.geteuid() == 0


def refusal(*, found: str, unconfined_checks: bool, unconfined_agent: bool, platform: str | None = None) -> str:
    """Why the loop must not start, or ``""``: a run with no mechanism (``found`` is ``""``) needs the
    operator to say so for the checks and for the agent, each with its own flag."""

    missing = [name for name, said in (("--unconfined-checks", unconfined_checks),
                                       ("--unconfined-agent", unconfined_agent)) if not said]
    if found or not missing:
        return ""
    opt_out = " and ".join(missing)
    if (platform or sys.platform) == "darwin":
        return ("macOS offers no sandbox this loop can use, and the checks run the change's own code while the "
                "agent runs on other people's text: run the loop in a Linux virtual machine or container, or "
                f"say so with {opt_out}, which run them with everything your account reaches")
    if running_as_root():
        return ("the loop runs as root, where a sandbox's root is the machine's own and confines nothing, and the "
                "checks run the change's own code while the agent runs on other people's text: run the loop as an "
                f"unprivileged account (a user of its own in the container or virtual machine), or say so with "
                f"{opt_out}, which run them with everything your account reaches")
    return ("this machine offers no sandbox (neither user and mount namespaces with util-linux's unshare, mount "
            "and setpriv, nor bwrap), and the checks run the change's own code while the agent runs on other "
            "people's text: allow unprivileged user namespaces, install bubblewrap, run the loop in a container, "
            f"or say so with {opt_out}, which run them with everything your account reaches")


@dataclass(frozen=True, slots=True)
class Sandbox:
    """How one kind of command is confined. ``hidden`` directories are replaced by empty ones, ``writable``
    and ``readable`` paths are bound back into them, and ``network`` says whether the command has one."""

    kind: str
    hidden: tuple[Path, ...] = ()
    #: Whether the commands also get a process table of their own. A namespace without a matching ``/proc``
    #: breaks a program that reads ``/proc/self/exe``, Lean's own launcher among them, so it is taken only
    #: where mounting one works (see :func:`pid_namespace_works`).
    pids: bool = False
    writable: tuple[Path, ...] = ()
    readable: tuple[Path, ...] = ()
    network: bool = False
    #: What to say about it in a log line or a report.
    summary: str = field(default="")

    def wrap(self, command: Sequence[str], *, cwd: Path) -> list[str]:
        """``command``, confined. Without a mechanism (``kind`` is ``""``) it is returned as it is."""

        argv = [os.fspath(part) for part in command]
        if self.kind == "bwrap":
            return self._bwrap(argv, cwd)
        if self.kind == "unshare":
            return self._unshare(argv, cwd)
        return argv

    def _bwrap(self, argv: list[str], cwd: Path) -> list[str]:
        out = ["bwrap", "--die-with-parent", "--unshare-user", "--unshare-ipc", "--unshare-uts", "--unshare-pid",
               "--cap-drop", "ALL", "--new-session"]
        if not self.network:
            out.append("--unshare-net")
        out += ["--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev"]
        for path in self.hidden:
            out += ["--tmpfs", str(path)]
        for path in self.readable:
            if path.exists():
                out += ["--ro-bind", str(path), str(path)]
        for path in self.writable:
            if path.exists():
                out += ["--bind", str(path), str(path)]
        return out + ["--chdir", str(cwd), "--", *argv]

    def _unshare(self, argv: list[str], cwd: Path) -> list[str]:
        """The same, with the mounts made by hand inside a user, mount and process namespace.

        Each path to keep is bound into a staging tree on a temporary filesystem of its own first, since the
        home that holds it is about to be replaced by an empty one. Every mount is then made read-only, so
        what the command may write is exactly what is bound back after that; the staging mounts go, so a
        read-only path cannot be reached under another name; the mount table is then read again, and a
        mount the walk could not make read-only stops the script before the command starts
        (:func:`read_only_check`); and the command runs through ``setpriv`` with no capability left, so it
        cannot undo any of it.
        """

        kept = [(path, False) for path in self.writable if path.exists()]
        kept += [(path, True) for path in self.readable if path.exists()]
        # Shallowest first: a path bound back inside another is applied after it, not hidden by it.
        kept.sort(key=lambda item: len(item[0].parts))
        stage = f"{STAGE_ROOT}/.autoform-work-keep"
        lines = [
            "set -e",
            "mount --make-rprivate / 2>/dev/null || mount --make-rslave / 2>/dev/null || true",
            *(["mount -t proc proc /proc"] if self.pids else []),
            # The namespace starts with its loopback down, and a project's own checks may serve on it.
            *([] if self.network else ["ip link set lo up 2>/dev/null || ifconfig lo up 2>/dev/null || true"]),

            # The staging tree is made first, before any home is replaced, and on a filesystem of its own.
            f"mkdir -p {STAGE_ROOT}",
            f"mount -t tmpfs tmpfs {STAGE_ROOT}",
            f"mkdir -p {stage}",
        ]
        for index, (path, _) in enumerate(kept):
            lines += [f"mkdir -p {stage}/{index}", f"mount --bind {shlex.quote(str(path))} {stage}/{index}"]
        for path in self.hidden:
            if str(path) != STAGE_ROOT:
                quoted = shlex.quote(str(path))
                lines.append(f"if [ -d {quoted} ]; then mount -t tmpfs tmpfs {quoted}; fi")
        # The read-only walk below leaves /dev alone, so the shared memory filesystem is emptied here.
        for path, _ in kept:
            lines.append(f"mkdir -p {shlex.quote(str(path))}")
        # Every mount read-only: what the command may write is only what comes back from the staging tree.
        lines += [
            "while read -r _ _ _ _ point rest; do",
            f'  case "$point" in {STAGE_ROOT}|{STAGE_ROOT}/*|/proc|/proc/*|/dev|/dev/*) continue ;; esac',
            '  mount -o remount,bind,ro "$point" 2>/dev/null || true',
            "done < /proc/self/mountinfo",
        ]
        for index, (path, read_only) in enumerate(kept):
            quoted = shlex.quote(str(path))
            lines.append(f"mount --bind {stage}/{index} {quoted}")
            if read_only:
                lines.append(f"mount -o remount,ro,bind {quoted}")
            lines.append(f"umount -l {stage}/{index}")
        lines += [
            f"mount -o remount,bind,ro {STAGE_ROOT} 2>/dev/null || true",
            # A remount the walk could not make is not taken on trust: nothing starts while one is left.
            *read_only_check([path for path, read_only in kept if not read_only]),
            f"cd {shlex.quote(str(cwd))}",
            # No capability survives into the command, so it cannot unmount what hides the account's files.
            'exec setpriv --inh-caps=-all --ambient-caps=-all --bounding-set=-all --no-new-privs -- "$@"',
        ]
        # --map-root-user, not --map-current-user: util-linux's mount(8) refuses to run for a non-root
        # effective user even where the namespace gives it the capability. The namespace's root is this
        # account outside it, so nothing it writes is owned by anyone else, and setpriv drops it anyway.
        command = ["unshare", "--user", "--map-root-user", "--mount", *(["--pid", "--fork"] if self.pids else [])]
        if not self.network:
            command.append("--net")
        return command + ["--", "/bin/sh", "-c", "\n".join(lines), "autoform-work-sandbox", *argv]


def _mountinfo_path(path: Path) -> str:
    """``path`` as ``/proc/self/mountinfo`` spells a mount point, with its octal escapes."""

    return "".join({" ": "\\040", "\t": "\\011", "\n": "\\012", "\\": "\\134"}.get(char, char)
                   for char in str(path))


# What the read-only check runs over the mount table: a mount is out of reach when it, or a mount it sits
# under, has another mounted over it by a mount that is not on its own way down; of the rest, a writable one
# is printed unless it is expected. `keep` holds the paths bound back writable, one per line, spelled as
# the mount table spells them; `root_only` the filesystem types only the machine's root may write.
_STILL_WRITABLE = r"""
{
    parent[$1] = $2; point[$1] = $5; options[$1] = $6; order[++count] = $1
    for (field = 7; field <= NF; field++) if ($field == "-") { kind[$1] = $(field + 1); break }
    over[$2 SUBSEP $5] = $1
}
END {
    split(ENVIRON["keep"], kept, "\n"); split(ENVIRON["root_only"], types, " ")
    for (name in types) root_only[types[name]] = 1
    for (index_ = 1; index_ <= count; index_++) {
        mount = order[index_]
        if (options[mount] !~ /(^|,)rw(,|$)/) continue
        hidden = 0; below = ""; at = mount; steps = 0
        while ((at in parent) && steps++ < 10000) {
            if (((at SUBSEP point[at]) in over) && over[at SUBSEP point[at]] != below) { hidden = 1; break }
            below = at; at = parent[at]
        }
        if (hidden) continue
        where = point[mount]
        if (where == "/proc" || index(where, "/proc/") == 1 || where == "/dev" || index(where, "/dev/") == 1) continue
        expected = 0
        for (name in kept) if (kept[name] != "" && (where == kept[name] || index(where, kept[name] "/") == 1)) expected = 1
        if (expected || (kind[mount] in root_only)) continue
        printf " %s", where
    }
}
"""


def read_only_check(writable: Sequence[Path], *, source: str = "/proc/self/mountinfo") -> list[str]:
    """Shell lines that stop the namespace script if a mount the command could reach is still writable.

    The read-only walk ignores a remount that fails, since some mounts refuse one from inside a user
    namespace. Here every mount still writable is looked at again: one that something is mounted over, or
    that sits under such a mount, is out of reach, and ``/proc``, ``/dev``, the paths bound back writable
    (with what lies under them) and the kernel filesystems only the machine's root may write
    (:data:`ROOT_ONLY_FILESYSTEMS`) are expected. Any other is named on standard error and the script exits
    with status 125 before the command runs; so does a check that cannot run at all.
    """

    keep = "\n".join(_mountinfo_path(path) for path in writable)
    return [
        f"still=$(keep={shlex.quote(keep)} root_only={shlex.quote(' '.join(ROOT_ONLY_FILESYSTEMS))} "
        f"LC_ALL=C awk {shlex.quote(_STILL_WRITABLE)} {shlex.quote(source)}) || exit 125",
        'if [ -n "$still" ]; then',
        '  echo "autoform-work-sandbox: these mounts are still writable, so nothing runs:$still" >&2',
        "  exit 125",
        "fi",
    ]


def toolchain_paths(elan_home: Path | None) -> list[Path]:
    """``elan_home`` and every toolchain directory it names that lies outside it.

    ``elan toolchain link`` leaves a symbolic link in ``<ELAN_HOME>/toolchains`` pointing anywhere, so a
    toolchain's own files can live outside the store; binding only the store would hide the compiler.
    """

    if elan_home is None:
        return []
    found = [elan_home]
    try:
        for entry in sorted((elan_home / "toolchains").iterdir()):
            target = entry.resolve()
            if not target.is_relative_to(elan_home) and target.exists():
                found.append(target)
    except OSError:
        pass
    return found


def install_root(program: Path) -> list[Path]:
    """The directories a program needs of its own: where it sits, and its install root when it has one.

    A program's parent directory is never bound on its own account: `~/.local/bin/node` would make the
    whole of `~/.local` reachable, and with it another tool's stored credentials and the loop's own state.
    A parent is bound only when it looks like one install — a virtual environment (`pyvenv.cfg`) or a Node
    package root (`lib/node_modules`) — and never when it is one of the directories a home keeps many
    unrelated things in.
    """

    found = [program.parent, program.resolve().parent]
    for place in (program.parent, program.resolve().parent):
        root = place.parent
        if root in shared_directories() or root == Path(os.path.expanduser("~")):
            continue
        if (root / "pyvenv.cfg").is_file() or (root / "lib" / "node_modules").is_dir():
            found.append(root)
    return list(dict.fromkeys(found))


#: Directories a home keeps many unrelated things in — another tool's stored credentials, the loop's own
#: state — which are never bound: a program sitting in one is no reason to open the rest of it. The
#: directories that hold programs and libraries (`~/.local/bin`, `~/.local/lib/pythonX.Y`) are not here.
_SHARED_NAMES = (".local", ".local/share", ".local/state", ".config", ".cache", "opt")


def shared_directories() -> frozenset[Path]:
    """Those directories, under the home this process has now."""

    home = Path(os.path.expanduser("~"))
    return frozenset(home / name for name in _SHARED_NAMES)


def choose(*, kind: str | None = None, home: Path, writable: Sequence[Path] = (),
           readable: Sequence[Path] = (), hide: Sequence[Path] = (), network: bool = False) -> Sandbox:
    """A sandbox for commands that should see ``home`` and the named paths and nothing else of the account.

    ``home`` is the home the commands run with, which must be writable; the operator's own home, the
    temporary directories and the session's runtime directory are hidden, with ``hide`` beside them. ``kind`` names the mechanism, or
    ``None`` to take what the machine offers; a :class:`Sandbox` whose ``kind`` is ``""`` confines nothing.
    """

    found = mechanism() if kind is None else kind
    pids = found == "unshare" and pid_namespace_works()
    operator = Path(os.path.expanduser("~"))
    # /dev/shm is a filesystem anyone on the machine can write and read, and it outlives the command.
    hidden = [operator, Path("/tmp"), Path(STAGE_ROOT), Path("/dev/shm"), Path(CGROUP_ROOT), *hide]
    runtime = Path(RUNTIME_DIR.format(uid=os.getuid()))
    if runtime.is_dir():
        hidden.append(runtime)
    keep_writable = list(dict.fromkeys([home, *writable]))
    # A path the commands must write is never also bound read-only: a program found inside one (an agent's
    # own install under a path the operator named, say) would otherwise make the whole of it read-only.
    # Nor is a path outside every hidden directory bound at all: the rest of the filesystem is already
    # there, read-only, so binding `/usr` or a checkout of its own would add nothing and can fail.
    keep_readable = [path for path in dict.fromkeys(readable)
                     # Never a directory a home keeps many unrelated things in: another tool's stored
                     # credentials live in those, and a program sitting in one is not a reason to open it.
                     if path not in shared_directories()
                     and any(path.is_relative_to(place) for place in hidden)
                     and not any(path == place or path.is_relative_to(place) for place in keep_writable)
                     # Nor a directory that holds one of the hidden ones: binding it back would undo them.
                     and not any(place != path and place.is_relative_to(path) for place in hidden)]
    summary = (f"{found}: an empty home, temporary directory and runtime directory, every other mount "
               "read-only, no capability"
               + (", a process table of its own" if pids or found == "bwrap" else "")
               + ("" if network else ", and no network")) if found else "none"
    return Sandbox(kind=found, hidden=tuple(hidden), writable=tuple(keep_writable),
                   readable=tuple(keep_readable), pids=pids, network=network, summary=summary)
