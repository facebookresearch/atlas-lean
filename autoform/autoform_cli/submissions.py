"""`autoform submission create`: hand in your pull request.

docs/contributing/working.md#handing-it-in asks the author to run the public-reference check of what goes public,
then to mark the draft ready for review. `submission create` runs upstream main's copy of that check on the branch
the contributor works on, then pushes the commit it checked and marks its pull request ready, through the
contributor's `gh`; CI runs the full checks. With --local-checks it first runs the checks of what the branch changes
(scripts/check.sh preflight and the focused checks below, never a whole cold build): from the clone, in the
foreground, with their output on the terminal and without the contributor's GitHub login.
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import time
from collections.abc import Callable
from pathlib import Path

from . import github, picker
from .lean_probe import SkeletonError, lean_libraries, module_of
from .picker import Failure

#: What `submission create` reads of the pull request.
FIELDS = "number,state,isDraft,baseRefName,headRefName,headRepository,headRepositoryOwner,author,title,body,url"
#: How many times, a second apart, the pull request's head is read after the push, which GitHub may show late.
HEAD_READS = 10
#: A check: the label it runs under, and what runs it, giving its exit status.
Check = tuple[str, Callable[[], int]]


def add_parser(subparsers: argparse._SubParsersAction) -> None:
    submission = subparsers.add_parser(
        "submission", help="hand in your pull request: run its checks, push it and mark it ready",
        description="Hand in your work for review.\n\nDocs: docs/contributing/working.md#handing-it-in",
        formatter_class=argparse.RawDescriptionHelpFormatter)
    actions = submission.add_subparsers(dest="action", required=True)
    create = actions.add_parser(
        "create", help="push your branch, after main's public-reference check, and mark its pull request ready",
        description="Run upstream main's public-reference check on what the branch would publish, push the commit\n"
        "it checked to the pull request's branch and mark the pull request ready for review; CI runs the full\n"
        "checks. --local-checks first runs here the focused checks of what the branch changes since main: as you,\n"
        "without the GitHub token variables or gh's login, but with your home directory reachable.\n\nDocs: "
        "docs/contributing/working.md#handing-it-in, docs/contributing/working.md#public-references",
        formatter_class=argparse.RawDescriptionHelpFormatter)
    create.add_argument("--pr", type=picker.positive, metavar="N",
                        help="the pull request to hand in (default: the one of the current branch)")
    create.add_argument("--remote", default="origin",
                        help="the remote that pushes to the pull request's branch (default origin)")
    create.add_argument("--local-checks", action="store_true",
                        help="first run here the checks of what the branch changes, which CI runs anyway")
    create.set_defaults(handler=create_submission)


def create_submission(args: argparse.Namespace) -> int:
    root = github.checkout()
    pr, url = pull_request(root, args.pr, args.remote)
    branch = pr["headRefName"]
    main = github.fetch_main(root)
    tip = pushed_tip(root, url, args.remote, branch)
    checked = github.git(root, "rev-parse", "HEAD")  # the commit that is read, checked and pushed
    metadata = {"branch": branch, "title": pr["title"], "body": pr["body"]}
    with github.without_github_login() as environment:
        checks, skipped = plan(root, changed_paths(root, main, checked), main, tip, checked, metadata,
                               environment if args.local_checks else None)
        for note in skipped:
            print(f"note: {note}", file=sys.stderr)
        failed = run(checks, lambda: at(root, checked))
    if failed:
        raise Failure(f"{len(failed)} of {len(checks)} checks failed ({'; '.join(failed)}), so nothing was pushed: "
                      "fix them, commit, and run this again")
    if not at(root, checked):
        raise Failure(MOVED)
    push(root, url, checked, args.remote, branch)
    print(f"Pushed {checked} to {picker.shown(branch)} on {picker.shown(args.remote)}.")
    await_head(pr["number"], checked)
    if pr["isDraft"]:
        github.gh("pr", "ready", str(pr["number"]))
    print(f"#{pr['number']} {'is now' if pr['isDraft'] else 'was already'} ready for review: {picker.shown(pr['url'])}")
    print("\nThese checks ran and passed (for the Checks section of the pull request's description):")
    print("\n".join([f"- `{label}`" for label, _ in checks] + [f"- {note}" for note in skipped]))
    if not args.local_checks:
        print("CI runs the full checks; `autoform submission create --local-checks` runs them here first.")
    return 0


def pull_request(root: Path, wanted: int | None, remote: str) -> tuple[dict, str]:
    """The pull request to hand in, number *wanted* or else the current branch's, and the address *remote* pushes to;
    Failure unless the pull request is open, on main and yours, the worktree is clean, and that address is the pull
    request's head repository, owner and name (`git remote get-url --push`: where a push really goes)."""
    pr = github.gh_json("pr", "view", *([str(wanted)] if wanted else []), "--json", FIELDS)
    try:
        number, state, base, author = pr["number"], pr["state"], pr["baseRefName"], pr["author"]["login"]
        repository = f"{pr['headRepositoryOwner']['login']}/{pr['headRepository']['name']}"
        pr["body"] = pr["body"] or ""
    except (KeyError, TypeError):  # headRepository is null once the fork is deleted
        raise Failure("gh pr view did not describe the pull request and its head repository") from None
    me = github.login()
    if state != "OPEN":
        raise Failure(f"#{number} is {state.lower()}: only an open pull request is handed in")
    if base != "main":
        raise Failure(f"#{number} is based on {base}, not main")
    if author.casefold() != me.casefold():
        raise Failure(f"#{number} is {author}'s, and gh is logged in as {me}: hand in only your own pull request")
    if github.git(root, "status", "--porcelain"):
        raise Failure("the worktree has uncommitted changes or untracked files: commit or remove them first, so that "
                      "the checks see what is pushed")
    url = github.git(root, "remote", "get-url", "--push", "--", remote)
    match = github.REMOTE_URL.fullmatch(url)
    if match is None or f"{match[1]}/{match[2]}".casefold() != repository.casefold():
        raise Failure(f"--remote {remote} does not push to {repository}, the repository of #{number}'s branch: pass "
                      "the remote that does")
    return pr, url


def pushed_tip(root: Path, url: str, remote: str, branch: str) -> str:
    """*branch*'s commit at *url*, fetched; Failure when HEAD lacks it, since the push would then be refused."""
    github.git(root, "fetch", "--quiet", "--no-tags", url, f"refs/heads/{branch}")
    tip = github.git(root, "rev-parse", "FETCH_HEAD")
    try:
        github.git(root, "merge-base", "--is-ancestor", tip, "HEAD")
    except Failure:
        raise Failure(integrate_first(remote, branch)) from None
    return tip


def integrate_first(remote: str, branch: str) -> str:
    return (f"{branch} on {remote} has commits that HEAD lacks: integrate them first (git pull {remote} {branch}), "
            "then run this again")


def changed_paths(root: Path, main: str, head: str) -> dict[str, str]:
    """Each path *head* changes since its merge base with upstream *main*, with git's status letter (A, M, D...)."""
    base = github.git(root, "merge-base", head, main)
    fields = github.git(root, "diff", "--name-status", "--no-renames", "-z", base, head).split("\0")
    return dict(zip(fields[1::2], fields[0::2]))


def lean_modules(root: Path, changed: dict[str, str], checked: str, environment: dict[str, str]) -> list[str]:
    """The library modules the branch adds or modifies, as its Lake configuration's libraries name them: MathlibExt.A.B
    for library/MathlibExt/A/B.lean, MathlibExtTest.A for library/tests/MathlibExtTest/A.lean. Lake runs a lakefile.lean
    to read it, so this is held to the rules of the branch's other checks: only while the worktree holds the commit
    *checked*, Failure otherwise, and in *environment*, which holds no GitHub login."""
    paths = [root / path for path, status in changed.items() if status in ("A", "M") and path.endswith(".lean")]
    if not paths:
        return []
    if not at(root, checked):
        raise Failure(MOVED)
    try:
        libraries = lean_libraries(root, env=environment)
    except SkeletonError as error:
        raise Failure(str(error)) from None
    return sorted({module for path in paths if (module := module_of(path, libraries)) is not None})


def plan(root: Path, changed: dict[str, str], main: str, tip: str, checked: str, metadata: dict,
         environment: dict[str, str] | None) -> tuple[list[Check], list[str]]:
    """The checks that apply to what the branch *changed*, and a note for each left out. The public-reference check
    scans the *checked* commit's history that is not yet public (on *main* or the pushed *tip*), with the branch,
    title and body in *metadata*; the local checks, the branch's own, run as ci.yml runs them, in *environment*, which
    holds no GitHub login (github.without_github_login), or not at all when it is None, without --local-checks. Only
    with them does planning itself run code of the branch, a lakefile.lean, and under the same rules (lean_modules)."""
    checks: list[Check] = [
        ("python3 scripts/checks/check_public_references.py",
         lambda: github.public_references(root, main, checked, metadata, [main, tip])),
    ]
    if environment is None:
        return checks, []
    checks.append(("scripts/check.sh preflight", lambda: subprocess.run(
        ["scripts/check.sh", "preflight"], cwd=root, env=environment, check=False).returncode))
    skipped = []
    if modules := lean_modules(root, changed, checked, environment):
        checks.append((f"lake build {' '.join(modules)}", lambda: subprocess.run(
            ["lake", "build", *modules], cwd=root, env=environment, check=False).returncode))
    else:
        skipped.append("no `lake build`: the branch adds or modifies no library Lean module")
    if any(path.startswith("graph/") for path in changed):
        from .__main__ import main as autoform  # which imports this module

        # As ci.yml's graph job runs it, in this process, without the warnings about the site's pages: they never fail
        # the check, `autoform render` reports them, and main, given its arguments, reads the pages in this process
        # alone, which takes minutes on the whole graph.
        checks.append(("autoform check graph --lean-root . --no-site-warnings", lambda: autoform(
            ["check", str(root / "graph"), "--lean-root", str(root), "--no-site-warnings"])))
    if any(path.startswith("autoform/") for path in changed):  # with the dev tools, in case they are not installed
        for tool in (["ruff", "check", "autoform_cli", "tests"], ["pytest", "-q", "-n", "auto"]):
            checks.append((f"cd autoform && uv run --frozen --extra dev {' '.join(tool)}",
                           lambda tool=tool: subprocess.run(["uv", "run", "--frozen", "--extra", "dev", *tool],
                                                            cwd=root / "autoform", env=environment,
                                                            check=False).returncode))
    return checks, skipped


def at(root: Path, commit: str) -> bool:
    """Whether the worktree still holds *commit*: HEAD is at it and no tracked file differs from it."""
    return github.git(root, "rev-parse", "HEAD") == commit and not github.git(root, "diff", "--name-only", "HEAD")


MOVED = ("the worktree left the commit to hand in during the checks, so nothing more ran and nothing was pushed: "
         "run this again once it stays on that commit")


def run(checks: list[Check], unchanged: Callable[[], bool]) -> list[str]:
    """Run every check under a `==> label` line, as scripts/check.sh does, and give back the labels of those that
    failed: each runs whatever the others did, so that the author sees every failure at once. Each starts only while
    *unchanged* says the worktree still holds the commit checked; Failure otherwise, so no check runs other code."""
    failed = []
    for label, check in checks:
        if not unchanged():
            raise Failure(MOVED)
        print(f"==> {label}", flush=True)
        try:
            passed = check() == 0
        except OSError as error:  # its program is missing
            print(f"error: `{label}` could not start ({error.strerror or error}): is its program installed?",
                  file=sys.stderr)
            passed = False
        if not passed:
            failed.append(label)
    return failed


def push(root: Path, url: str, commit: str, remote: str, branch: str) -> None:
    """Push *commit* to *branch* at *url*, never forced; Failure telling the author to integrate first when the branch
    moved since it was fetched."""
    try:
        github.git(root, "push", "--quiet", url, f"{commit}:refs/heads/{branch}")
    except Failure as failure:
        if "(non-fast-forward)" in str(failure) or "(fetch first)" in str(failure):
            raise Failure(integrate_first(remote, branch)) from None
        raise


def await_head(number: int, commit: str) -> None:
    """Return once GitHub shows *commit* as pull request *number*'s head; Failure when it keeps showing another, so
    that only the commit checked and pushed is marked ready."""
    for _ in range(HEAD_READS):
        head = github.gh_json("pr", "view", str(number), "--json", "headRefOid")["headRefOid"]
        if head == commit:
            return
        time.sleep(1)
    raise Failure(f"GitHub shows #{number}'s head at {head}, not at the commit checked and pushed, {commit}, so it was "
                  "not marked ready: check its branch, then run this again")
