"""Git operations of the work loop: fetching the base branch, worker worktrees, commits and guarded pushes.

The harness is the only writer to a remote. A push names an explicit refspec,
leases the branch on the value it last saw (create-only for a new branch),
refuses the base and default branches and any branch outside the configured
prefix, and checks afterwards that the remote holds exactly what was pushed.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from collections.abc import Mapping, Sequence
from pathlib import Path

from .. import lean_probe
from . import workspace

# A hunk header of `git diff -U0`: the new side's first line and line count.
_HUNK = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", re.MULTILINE)
_GITHUB_URL = re.compile(r"(?:github\.com[:/])([^/:\s]+)/([^/\s]+?)(?:\.git)?/?$")
BASE_REF_PREFIX = "refs/autoform-work/base/"
# Settings every Git call of the loop's overrides. A worker's worktree shares the checkout's Git directory,
# so a hook or a filesystem monitor left there by an agent, or by the code a check builds, would run inside
# the loop's own calls, which carry the operator's credentials. `/dev/null` is not a directory, so no hook is
# ever found there, and nothing can turn it into one.
SAFE_GIT_OPTIONS = ("-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false")

# The repository settings a run of an agent or of the checks must leave alone, read around each of them: a
# changed one can make a later Git call of the loop's run a program or send a credential elsewhere.
_WATCHED_SETTINGS = ("config", "info")


class GitError(RuntimeError):
    pass


def run_command(
    command: Sequence[str | os.PathLike[str]],
    *,
    cwd: Path | None = None,
    env: Mapping[str, str] | None = None,
    timeout: float = 600,
    output_limit: int = 64 * 1024 * 1024,
    check: bool = False,
) -> subprocess.CompletedProcess[str]:
    """Run a program other than Git through Autoform's bounded runner (time, output and every descendant).

    ``check`` raises :class:`GitError` naming the output's tail on a nonzero exit status; a time limit, an
    output limit or a termination signal always raises it.
    """

    argv = [os.fspath(part) for part in command]
    try:
        result = lean_probe.run_command(argv, cwd=cwd, timeout=timeout, env=None if env is None else dict(env),
                                        output_limit=output_limit)
    except (lean_probe.SkeletonError, OSError) as error:
        raise GitError(f"{' '.join(argv)[:200]}: {error}") from error
    if check and result.returncode != 0:
        tail = (result.stderr or result.stdout or "").strip()[-3000:]
        raise GitError(f"{' '.join(argv)[:200]} failed with exit status {result.returncode}: {tail}")
    return result


#: Where a worktree's Git directories really are, recorded when it is made. A later call takes them from
#: here rather than from the worktree's `.git` file, which the code a check builds can rewrite.
_PINNED: dict[str, dict[str, str]] = {}


def pin_worktree(path: Path) -> dict[str, str]:
    """Record ``path``'s Git directories and return them as Git's own variables.

    A worktree's `.git` is a file naming its Git directory, and that directory names the common one. Both
    are writable by whatever runs in the worktree, so a later call of the loop's — which carries the
    operator's credentials — could be pointed at a repository someone else wrote. Every call below in a
    pinned worktree names the directories recorded here instead.
    """

    found: dict[str, str] = {}
    gitdir = git(path, "rev-parse", "--absolute-git-dir", check=False)
    common = git(path, "rev-parse", "--path-format=absolute", "--git-common-dir", check=False)
    if gitdir.returncode == 0 and gitdir.stdout.strip():
        found["GIT_DIR"] = gitdir.stdout.strip()
    if common.returncode == 0 and common.stdout.strip():
        found["GIT_COMMON_DIR"] = common.stdout.strip()
    if found:
        found["GIT_WORK_TREE"] = str(path.resolve())
        _PINNED[str(path.resolve())] = found
    return found


def pinned_env(cwd: Path | None, env: Mapping[str, str] | None) -> dict[str, str] | None:
    """``env`` with the recorded Git directories of ``cwd``, if it is a pinned worktree."""

    if cwd is None:
        return None if env is None else dict(env)
    found = _PINNED.get(str(Path(cwd).resolve()))
    if not found:
        return None if env is None else dict(env)
    return {**(dict(os.environ) if env is None else dict(env)), **found}


def git(
    cwd: Path | None,
    *args: str,
    check: bool = True,
    timeout: float | None = 600,
    env: Mapping[str, str] | None = None,
    input_text: str | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run Git with the loop's own safe settings (:data:`SAFE_GIT_OPTIONS`); ``check`` raises
    :class:`GitError` naming its output's tail."""

    try:
        result = subprocess.run(
            ["git", *SAFE_GIT_OPTIONS, *args],
            cwd=cwd,
            env=pinned_env(cwd, env),
            input=input_text,
            text=True,
            errors="replace",
            capture_output=True,
            timeout=timeout,
            stdin=None if input_text is not None else subprocess.DEVNULL,
        )
    except subprocess.TimeoutExpired as error:
        raise GitError(f"git {' '.join(args)[:200]} ran out of time after {timeout}s") from error
    except OSError as error:
        raise GitError(f"cannot run git: {error}") from error
    if check and result.returncode != 0:
        tail = (result.stderr or result.stdout or "").strip()[-3000:]
        raise GitError(f"git {' '.join(args)[:200]} failed with exit status {result.returncode}: {tail}")
    return result


def network_env(base: Mapping[str, str] | None = None) -> dict[str, str]:
    env = dict(os.environ if base is None else base)
    env["GIT_TERMINAL_PROMPT"] = "0"
    return env


def toplevel(path: Path) -> Path:
    return Path(git(path, "rev-parse", "--show-toplevel").stdout.strip())


def github_repository(url: str) -> str | None:
    """``owner/name`` of a GitHub remote URL (HTTPS or SSH), else ``None``."""

    match = _GITHUB_URL.search(url.strip())
    return f"{match.group(1)}/{match.group(2)}" if match else None


def remote_url(repository: str) -> str:
    # AUTOFORM_WORK_GIT_BASE replaces https://github.com/ (tests point it at local bare repositories).
    base = os.environ.get("AUTOFORM_WORK_GIT_BASE", "https://github.com/")
    return f"{base.rstrip('/')}/{repository}.git"


def fetch_branch(checkout: Path, repository: str, branch: str, *, env: Mapping[str, str] | None = None) -> str:
    """Fetch ``branch`` of ``repository`` into ``refs/autoform-work/base/<branch>`` and return its commit.

    The loop keeps its own ref, so it never moves the checkout's branches or remotes.
    """

    ref = BASE_REF_PREFIX + branch
    git(
        checkout, "fetch", "--quiet", "--no-tags", remote_url(repository), f"+refs/heads/{branch}:{ref}",
        env=network_env(env), timeout=1800,
    )
    return git(checkout, "rev-parse", ref).stdout.strip()


def fetch_commit(checkout: Path, url: str, ref: str, *, env: Mapping[str, str] | None = None) -> str:
    """Fetch one branch of ``url`` into ``refs/autoform-work/heads/<ref>`` and return its commit."""

    local = "refs/autoform-work/heads/" + ref
    git(checkout, "fetch", "--quiet", "--no-tags", url, f"+refs/heads/{ref}:{local}", env=network_env(env), timeout=1800)
    return git(checkout, "rev-parse", local).stdout.strip()


def fetch_pull_head(checkout: Path, repository: str, number: int, *, env: Mapping[str, str] | None = None) -> str:
    """Fetch pull request ``number``'s head from ``repository`` (``refs/pull/<number>/head``, which GitHub keeps
    for forks' pull requests too) into ``refs/autoform-work/pulls/<number>`` and return its commit."""

    local = f"refs/autoform-work/pulls/{number}"
    git(checkout, "fetch", "--quiet", "--no-tags", remote_url(repository), f"+refs/pull/{number}/head:{local}",
        env=network_env(env), timeout=1800)
    return git(checkout, "rev-parse", local).stdout.strip()


def set_writable(path: Path, writable: bool) -> None:
    """Make the tracked files of a worktree read-only, or writable again (directories stay writable, so a build
    can still write ``.lake``)."""

    listing = git(path, "ls-files", "-z").stdout
    for name in listing.split("\0"):
        target = path / name
        if not name or target.is_symlink() or not target.is_file():
            continue
        # Through a handle opened without following a link: a file swapped for one meanwhile is skipped
        # rather than followed. The directories above it are the worktree's own, which a run may write
        # anyway, and this runs only after that run's descendants have been reaped.
        try:
            handle = os.open(target, os.O_RDONLY | os.O_NOFOLLOW)
        except OSError:
            continue
        try:
            mode = os.fstat(handle).st_mode
            os.fchmod(handle, (mode | 0o200) if writable else (mode & ~0o222))
        finally:
            os.close(handle)


def is_worktree_of(path: Path, checkout: Path) -> bool:
    if not (path / ".git").exists():
        return False
    mine = git(path, "rev-parse", "--path-format=absolute", "--git-common-dir", check=False)
    theirs = git(checkout, "rev-parse", "--path-format=absolute", "--git-common-dir", check=False)
    return mine.returncode == 0 and mine.stdout.strip() == theirs.stdout.strip()


def ensure_worktree(checkout: Path, path: Path, start: str) -> Path:
    """A detached worktree of ``checkout`` at ``path``, created at ``start`` when it does not exist yet."""

    if is_worktree_of(path, checkout):
        pin_worktree(path)
        return path
    if path.exists():
        raise GitError(f"{path} exists and is not a worktree of {checkout}; remove it or choose another --state-dir")
    path.parent.mkdir(parents=True, exist_ok=True)
    git(checkout, "worktree", "prune", check=False)
    git(checkout, "worktree", "add", "--quiet", "--detach", str(path), start, timeout=3600)
    pin_worktree(path)
    return path


def reset_worktree(path: Path, commit: str) -> None:
    """Throw away everything in the worktree but ``.lake`` and check out ``commit`` detached."""

    git(path, "merge", "--abort", check=False)
    git(path, "checkout", "--quiet", "--force", "--detach", commit, timeout=3600)
    git(path, "reset", "--quiet", "--hard", commit, timeout=3600)
    git(path, "clean", "-ffdxq", "-e", ".lake", timeout=3600)


def _copy_tree(source: Path, target: Path, box: object | None = None) -> None:
    """Copy a directory, sharing blocks where the filesystem can (reflink on Linux, clonefile on macOS).

    With ``box``, a sandbox, the copy runs inside it: this writes into the worktree, which a check may
    write too, so a link in the way can only ever name something that sandbox could already reach.
    """

    if sys.platform == "darwin":
        command = ["cp", "-cR", str(source), str(target)]
    else:
        command = ["cp", "-a", "--reflink=auto", str(source), str(target)]
    try:
        argv = command if box is None else box.wrap(command, cwd=target.parent)  # type: ignore[attr-defined]
        copied = run_command(argv, timeout=7200).returncode == 0
    except GitError:
        copied = False
    if not copied and box is None:
        shutil.rmtree(target, ignore_errors=True)
        shutil.copytree(source, target, symlinks=True)
    elif not copied:
        raise GitError(f"could not copy {source} into {target} inside the sandbox")


def prepare_lake(worktree: Path, checkout: Path, box: object | None = None) -> list[str]:
    """Give a worktree its own copy of the checkout's Lake packages and build; return what it did.

    The copies share blocks with the checkout where the filesystem can (reflink on Linux, clonefile on
    macOS), so they cost little there; they are copies, never links, as the Formalize skill's leaf procedure
    asks, so no worker's Lake can change the checkout's packages. The packages are copied again when the
    worktree's manifest stops matching the copy, and the build only once, so later builds are incremental.
    """

    done: list[str] = []
    copy = _copy_tree if box is None else (lambda source, target: _copy_tree(source, target, box))
    lake = worktree / ".lake"
    # What a check or an agent could leave here is a link to somewhere else in the account, and the copies
    # below remove and write whole directories: each of these is unlinked rather than followed.
    for name, path in (("", lake), ("/build", lake / "build"), ("/packages", lake / "packages")):
        if path.is_symlink():
            path.unlink()
            done.append(f"removed a linked .lake{name}")
    packages = lake / "packages"
    stamp = lake / "autoform-work-packages.json"
    source_packages = checkout / ".lake" / "packages"
    manifest = worktree / "lake-manifest.json"
    same = _same_file(manifest, checkout / "lake-manifest.json")
    if lake.exists() and not lake.is_dir():
        raise GitError(f"{lake} is not a directory")
    copied_for = stamp.read_bytes() if stamp.is_file() else None
    current = manifest.read_bytes() if manifest.is_file() else b""
    if same and source_packages.is_dir() and (not packages.exists() or copied_for != current):
        lake.mkdir(exist_ok=True)
        if packages.is_symlink():
            packages.unlink()
        shutil.rmtree(packages, ignore_errors=True)
        copy(source_packages, packages)
        stamp.unlink(missing_ok=True)
        stamp.write_bytes(current)
        done.append("copied the checkout's .lake/packages")
    build, source_build = lake / "build", checkout / ".lake" / "build"
    if build.exists() and not build.is_dir():
        raise GitError(f"{build} is not a directory")
    if not build.exists() and source_build.is_dir():
        lake.mkdir(exist_ok=True)
        copy(source_build, build)
        done.append("copied the checkout's .lake/build")
    return done


def _same_file(a: Path, b: Path) -> bool:
    try:
        return a.read_bytes() == b.read_bytes()
    except OSError:
        return False


def merge_base(path: Path, a: str, b: str) -> str:
    return git(path, "merge-base", a, b).stdout.strip()


def head(path: Path) -> str:
    return git(path, "rev-parse", "HEAD").stdout.strip()


# Plain diff output whatever the user's configuration says: no colour, no external diff driver or text conversion.
_PLAIN_DIFF = ("-c", "color.ui=false", "-c", "color.diff=false", "-c", "diff.external=", "-c", "core.quotePath=false")


# The lines of a diff that carry no content: a mode-only or binary change has nothing else.
_HEADER_LINES = ("diff --git ", "index ", "old mode ", "new mode ", "deleted file mode ", "new file mode ",
                 "similarity index ", "--- ", "+++ ", "Binary files ")


def changed_files(path: Path, base: str, tree: str | None = None) -> list[tuple[str, str]]:
    """``(status, path)`` of every change from ``base`` to ``tree`` (default: the worktree as it is, untracked
    files included)."""

    tree = tree or tree_of_worktree(path)
    # NUL-separated, so no path is quoted or escaped, whatever its characters.
    out = git(path, *_PLAIN_DIFF, "diff-tree", "-r", "--no-color", "--no-ext-diff", "--no-textconv",
              "--name-status", "--no-renames", "-z", base, tree).stdout
    fields = out.split("\0")
    rows: list[tuple[str, str]] = []
    for status, name in zip(fields[0::2], fields[1::2]):
        if status and name:
            rows.append((status.strip(), name))
    return rows


_EMPTY_BLOB = "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"


def added_lines(path: Path, base: str, name: str, tree: str | None = None) -> set[int]:
    """Line numbers (from 1) of ``name`` in ``tree`` (default: the index) that are new relative to ``base``."""

    sides = (base, tree) if tree else (base,)
    # --text: a `-diff` or `binary` attribute must not turn a Lean file's lines into "Binary files differ".
    diff = git(path, *_PLAIN_DIFF, "diff", *([] if tree else ["--cached"]), "--no-color", "--no-ext-diff",
               "--no-textconv", "--text", "-U0", "--no-renames", *sides, "--", name).stdout
    lines: set[int] = set()
    hunks = 0
    for match in _HUNK.finditer(diff):
        hunks += 1
        start, count = int(match.group(1)), int(match.group(2) or 1)
        lines.update(range(start, start + count))
    if not hunks:
        # No hunk is only right when the content did not change (a mode-only change, say) or is now empty.
        before = git(path, "rev-parse", "-q", "--verify", f"{base}:{name}", check=False).stdout.strip()
        after = git(path, "rev-parse", "-q", "--verify", f"{tree or ''}:{name}", check=False).stdout.strip()
        if after and before != after and after != _EMPTY_BLOB:
            raise GitError(f"cannot read the diff of {name}: its content changed but Git gave no hunk")
    return lines


def read_blob(path: Path, tree: str, name: str) -> str:
    """The text of ``name`` in ``tree``, decoded strictly: a source that is not UTF-8 is an error, not a guess."""

    try:
        done = subprocess.run(["git", *SAFE_GIT_OPTIONS, "cat-file", "blob", f"{tree}:{name}"], cwd=path,
                              env=pinned_env(path, None), capture_output=True, timeout=600, check=False)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise GitError(f"cannot read {name}: {error}") from error
    if done.returncode != 0:
        raise GitError(f"cannot read {name}: {done.stderr.decode(errors='replace').strip()[-500:]}")
    try:
        return done.stdout.decode("utf-8")
    except UnicodeDecodeError as error:
        raise GitError(f"{name} is not UTF-8: {error}") from error


def git_directories(worktree: Path) -> list[Path]:
    """The Git directories a worktree's settings live in: its own, and the checkout's common one."""

    found: list[Path] = []
    for option in ("--absolute-git-dir", "--path-format=absolute"):
        args = ["rev-parse", option] if option == "--absolute-git-dir" else ["rev-parse", option, "--git-common-dir"]
        done = git(worktree, *args, check=False)
        if done.returncode == 0 and done.stdout.strip():
            found.append(Path(done.stdout.strip()))
    return list(dict.fromkeys(found))


def settings_snapshot(worktree: Path) -> dict[str, bytes | None]:
    """The bytes of every settings file a run must leave alone: each Git directory's ``config``, the files
    under its ``info``, and each linked worktree's ``config.worktree``. ``None`` where a file is absent, so
    one that appears is noticed too."""

    found: dict[str, bytes | None] = {}
    for directory in git_directories(worktree):
        places = [directory / "config", *sorted((directory / "info").glob("*")),
                  *sorted(directory.glob("worktrees/*/config.worktree")),
                  # What says where the repository is: a worktree's `.git` file, and the directory's own
                  # `commondir` and `gitdir`. A rewritten one would send a later call elsewhere.
                  worktree / ".git", directory / "commondir", directory / "gitdir"]
        for path in places:
            try:
                found[str(path)] = path.read_bytes() if path.is_file() else None
            except OSError:
                found[str(path)] = None
    return found


def restore_settings(before: Mapping[str, bytes | None], repair: Path | None = None) -> list[str]:
    """Put back every settings file of ``before`` that changed, and name those that had; a file that
    appeared is removed.

    A link found in place of one is removed, never written through: writing through it would put the
    repository's settings in whatever file of the operator's it names. The one of these that lives where a
    sandboxed run may write, a worktree's ``.git`` file, is not written by the loop at all; with ``repair``,
    the checkout it belongs to, Git is asked to put it right from outside that directory instead.
    """

    changed: list[str] = []
    for name, data in before.items():
        path = Path(name)
        try:
            linked = path.is_symlink()
            now = None if linked else (workspace.read_bytes(path) if path.is_file() else None)
            if now == data and not linked:
                continue
            changed.append(f"{name} (a symbolic link)" if linked else name)
            if linked:
                path.unlink()
            if data is None:
                workspace.remove(path)
            elif path.name == ".git" and repair is not None:
                git(repair, "worktree", "repair", str(path.parent), check=False)
            else:
                workspace.write_bytes(path, data)
        except (OSError, workspace.UnsafePath) as error:
            changed.append(f"{name} ({error})")
    return sorted(changed)


def tree_of_worktree(path: Path) -> str:
    """The tree object of the worktree's files as they are, untracked files included."""

    git(path, "add", "--all")
    return git(path, "write-tree").stdout.strip()


def export_tree(repository: Path, commit: str, directory: str, destination: Path) -> Path:
    """Write ``directory`` (``""``: everything) as it is in ``commit``'s tree under ``destination``, replacing what
    was there; return ``destination``. The blobs are written as stored: no attribute, filter or archive rule
    applies."""

    shutil.rmtree(destination, ignore_errors=True)
    destination.mkdir(parents=True)
    listing = git(repository, "ls-tree", "-r", "-z", "--full-tree", commit, *(["--", directory] if directory else []))
    for entry in listing.stdout.split("\0"):
        if not entry:
            continue
        meta, _, name = entry.partition("\t")
        mode, kind, blob = meta.split()
        target = destination / name
        if kind != "blob" or not target.resolve().is_relative_to(destination.resolve()):
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        try:
            data = subprocess.run(["git", *SAFE_GIT_OPTIONS, "cat-file", "blob", blob], cwd=repository,
                                  env=pinned_env(repository, None), capture_output=True, timeout=600,
                                  check=True).stdout
        except (OSError, subprocess.SubprocessError) as error:
            raise GitError(f"git cat-file {blob}: {error}") from error
        if mode == "120000":
            target.symlink_to(data.decode("utf-8", errors="replace"))
            continue
        target.write_bytes(data)
        if mode == "100755":
            target.chmod(0o755)
    return destination


def identity(checkout: Path) -> tuple[str, str]:
    """The checkout's configured ``user.name`` and ``user.email``, which commits are made as."""

    name = git(checkout, "config", "user.name", check=False).stdout.strip()
    email = git(checkout, "config", "user.email", check=False).stdout.strip()
    if not name or not email:
        raise GitError("set git's user.name and user.email: the loop commits as you")
    return name, email


def commit(path: Path, message: str, *, author: tuple[str, str], tree: str | None = None) -> str:
    """Commit the worktree, or exactly ``tree`` when given (the tree that was verified), on top of HEAD and of
    a merge in progress; return the commit."""

    env = dict(os.environ)
    env.update(
        GIT_AUTHOR_NAME=author[0], GIT_AUTHOR_EMAIL=author[1], GIT_COMMITTER_NAME=author[0], GIT_COMMITTER_EMAIL=author[1]
    )
    git(path, "add", "--all")
    if tree is None:
        tree = git(path, "write-tree").stdout.strip()
    parents = ["-p", head(path)]
    merging = git(path, "rev-parse", "-q", "--verify", "MERGE_HEAD", check=False).stdout.strip()
    if merging:
        parents += ["-p", merging]
    made = git(path, "commit-tree", tree, *parents, "-F", "-", env=env, input_text=message).stdout.strip()
    if merging:
        git(path, "merge", "--quit")
    git(path, "reset", "--quiet", "--soft", made)
    return made


def check_branch_name(branch: str, *, prefix: str, protected: Sequence[str]) -> None:
    """Refuse a branch outside ``prefix``, a protected one, or a name Git would refuse."""

    if not branch.startswith(prefix) or branch == prefix:
        raise GitError(f"refusing to push {branch!r}: the loop pushes only branches under {prefix!r}")
    if branch in protected:
        raise GitError(f"refusing to push the protected branch {branch!r}")
    result = git(None, "check-ref-format", f"refs/heads/{branch}", check=False)
    if result.returncode != 0:
        raise GitError(f"refusing to push {branch!r}: not a valid branch name")


def credential_args(gh: str) -> list[str]:
    """Git options that take HTTPS credentials from ``gh`` and from nothing else."""

    return ["-c", "credential.helper=", "-c", f"credential.helper=!{gh} auth git-credential"]


def credential_env(env: Mapping[str, str], gh: str) -> dict[str, str]:
    """``GIT_CONFIG_*`` variables that add ``gh`` as git's HTTPS credential helper, after any already set."""

    try:
        count = int(env.get("GIT_CONFIG_COUNT", "0"))
    except ValueError:
        count = 0
    return {
        f"GIT_CONFIG_KEY_{count}": "credential.helper",
        f"GIT_CONFIG_VALUE_{count}": "",
        f"GIT_CONFIG_KEY_{count + 1}": "credential.helper",
        f"GIT_CONFIG_VALUE_{count + 1}": f"!{gh} auth git-credential",
        "GIT_CONFIG_COUNT": str(count + 2),
    }


def remote_branch(url: str, branch: str, *, gh: str, env: Mapping[str, str] | None = None) -> str | None:
    out = git(None, *credential_args(gh), "ls-remote", url, f"refs/heads/{branch}", env=network_env(env)).stdout.split()
    return out[0] if out else None


def safe_push(
    path: Path,
    *,
    url: str,
    commit_sha: str,
    branch: str,
    old: str | None,
    prefix: str,
    protected: Sequence[str],
    gh: str,
    env: Mapping[str, str] | None = None,
) -> None:
    """Push ``commit_sha`` to ``refs/heads/<branch>`` of ``url`` only, leased on ``old`` (``None``: create).

    An update must descend from ``old``, so a repair can only add commits, and no tag goes with the push.
    """

    check_branch_name(branch, prefix=prefix, protected=protected)
    if old is not None and git(path, "merge-base", "--is-ancestor", old, commit_sha, check=False).returncode != 0:
        raise GitError(f"refusing to push {branch}: {commit_sha} does not descend from its head {old}")
    lease = f"--force-with-lease=refs/heads/{branch}:{old or ''}"
    git(path, *credential_args(gh), "-c", "push.followTags=false", "push", "--quiet", "--no-verify",
        "--no-follow-tags", lease, url, f"{commit_sha}:refs/heads/{branch}", env=network_env(env), timeout=3600)
    now = remote_branch(url, branch, gh=gh, env=env)
    if now != commit_sha:
        raise GitError(f"after pushing {branch}, the remote holds {now}, not {commit_sha}")
