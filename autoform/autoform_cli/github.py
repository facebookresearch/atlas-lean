"""The contributor's own `gh` and `git`, which every GitHub write of autoform goes through.

autoform keeps no token: `gh` writes as the account it is logged in to, and `git` fetches and pushes with the
contributor's own credentials and configuration. The reads that need no login (the job list, the in-progress list and
the public claims) are the picker's, in picker.py. A failure raises the picker's Failure with the tool's own words, and
the command prints it as an error. What a command is about to publish (commits, a branch, a pull request's title and
description) first passes upstream main's public-reference check (public_references).
"""

from __future__ import annotations

import contextlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from pathlib import Path

from .picker import LOGIN, REPOSITORY, Failure

UPSTREAM = f"https://github.com/{REPOSITORY}"


def gh(*arguments: str, stdin: str | None = None) -> str:
    """`gh`'s output for *arguments*, run on REPOSITORY (GH_REPO); Failure with gh's error when it fails."""
    try:
        done = subprocess.run(["gh", *arguments], input=stdin, capture_output=True, text=True, check=False,
                              env={**os.environ, "GH_REPO": REPOSITORY})
    except OSError as error:
        raise Failure(f"gh could not run ({error}): install GitHub's CLI and run `gh auth login`") from None
    if done.returncode != 0:
        raise Failure(f"gh {' '.join(arguments[:2])}: {done.stderr.strip() or f'exit status {done.returncode}'}")
    return done.stdout


def gh_json(*arguments: str) -> object:
    """`gh`'s JSON answer for *arguments*."""
    try:
        return json.loads(gh(*arguments))
    except ValueError:
        raise Failure(f"gh {' '.join(arguments[:2])} did not answer JSON") from None


def login() -> str:
    """The login gh writes as."""
    name = gh("api", "user", "--jq", ".login").strip()
    if not LOGIN.fullmatch(name):
        raise Failure("gh did not say which account it is logged in to: run `gh auth login`")
    return name


#: Git as autoform runs it: with no hooks and no filesystem monitor, so that no command it runs (its status and its
#: push included) starts a program the branch may hold (core.hooksPath and core.fsmonitor can point into the checkout).
GIT = ["git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false"]


def git(root: Path, *arguments: str) -> str:
    """git's output in *root*, with the contributor's environment but no hooks or filesystem monitor (GIT); Failure
    with git's error when it fails."""
    try:
        done = subprocess.run([*GIT, *arguments], cwd=root, capture_output=True, text=True, check=False)
    except OSError as error:
        raise Failure(f"git could not run: {error}") from None
    if done.returncode != 0:
        raise Failure(f"git {arguments[0]}: {done.stderr.strip() or f'exit status {done.returncode}'}")
    return done.stdout.strip()


def push(root: Path, *arguments: str) -> tuple[str, str]:
    """`git push --porcelain` with *arguments*, in *root*, as git() runs git: the status lines it
    gives (for each ref a flag, `from:to` and a summary), and git's error, "" when it succeeded. A refused ref is no
    Failure: its line says how it was refused."""
    try:
        done = subprocess.run([*GIT, "push", "--porcelain", *arguments], cwd=root, capture_output=True, text=True,
                              check=False)
    except OSError as error:
        raise Failure(f"git could not run: {error}") from None
    return done.stdout, "" if done.returncode == 0 else done.stderr.strip() or f"exit status {done.returncode}"


def checkout() -> Path:
    """The top of the clone of atlas-lean the command runs in."""
    try:
        return Path(git(Path.cwd(), "rev-parse", "--show-toplevel"))
    except Failure:
        raise Failure("run this in a clone of atlas-lean") from None


def fetch_main(root: Path) -> str:
    """Upstream main's commit, fetched into *root* (as FETCH_HEAD) whatever its remotes are named."""
    git(root, "fetch", "--quiet", f"{UPSTREAM}.git", "main")
    return git(root, "rev-parse", "FETCH_HEAD")


#: A GitHub repository's address as a git remote spells it, giving its owner and its name.
REMOTE_URL = re.compile(r"(?:https://github\.com/|git@github\.com:|ssh://git@github\.com/)([A-Za-z0-9-]+)/"
                        r"([A-Za-z0-9._-]+?)(?:\.git)?/?")


def pr_number(url: str) -> int:
    """The number at the end of a pull request's address, as `gh pr create` prints it."""
    match = re.search(rf"github\.com/{re.escape(REPOSITORY)}/pull/([0-9]+)\s*$", url)
    if match is None:
        raise Failure(f"gh did not print a pull request of {REPOSITORY}")
    return int(match[1])


@contextlib.contextmanager
def without_github_login() -> Iterator[dict[str, str]]:
    """The contributor's environment for programs that must not reach their GitHub login, such as the checks of a
    branch, which run its code: without GH_TOKEN and GITHUB_TOKEN, and with GH_CONFIG_DIR a new empty folder, so that
    a `gh` they start finds no stored login. HOME stays, as elan and uv read it."""
    with tempfile.TemporaryDirectory(prefix="autoform-gh-") as empty:
        yield {name: value for name, value in os.environ.items() if name not in ("GH_TOKEN", "GITHUB_TOKEN")} | {
            "GH_CONFIG_DIR": empty}


def public_references(root: Path, main: str, head: str, metadata: dict, public: list[str]) -> int:
    """The public-reference check of docs/contributing/working.md on the commits *main*..*head* but for the history of
    *public*, which the public already has, and on *metadata*, the branch, title and body that go public with them:
    its exit status, 0 when it finds nothing, after its report on the standard error when it finds something. The
    check is upstream *main*'s scripts/checks/check_public_references.py, never the branch's own, run isolated
    (`python3 -I`) and without the contributor's GitHub login (without_github_login)."""
    script = git(root, "show", f"{main}:scripts/checks/check_public_references.py")
    with without_github_login() as environment, tempfile.TemporaryDirectory(prefix="autoform-") as scratch:
        checker, path = Path(scratch) / "check_public_references.py", Path(scratch) / "pr-metadata.json"
        checker.write_text(script, encoding="utf-8")
        path.write_text(json.dumps(metadata), encoding="utf-8")
        done = subprocess.run(["python3", "-I", str(checker), "--repo-root", str(root), "--base", main, "--head", head,
                               "--metadata", str(path), *[part for tip in public for part in ("--public", tip)]],
                              cwd=root, env=environment, capture_output=True, text=True, check=False)
    if done.returncode:
        print(f"{done.stdout or ''}{done.stderr or ''}", end="", file=sys.stderr)
    return done.returncode
