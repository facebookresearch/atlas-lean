"""`autoform merge list|acquire|batch-ready|enqueue|release`: run a merge task, for maintainers.

docs/infra/merging.md#merge-tasks is the specification and .agents/skills/atlas-merge-task the procedure. A merge task
is a pull request from a branch `merge/<area>[+<area>...]/<suffix>` that holds those areas while its holder lands
approved pull requests in them with main's scripts/landing/preflight.py. Run these from a clean checkout of upstream
main kept for this: they read main's .github/merge-areas.json and run main's preflight with the maintainer's own
`gh` login. acquire, batch-ready --areas, enqueue and release refuse any other checkout (main_checkout).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

from . import github, picker
from .picker import Failure

# An area's name, and a merge task's head branch, as main's scripts/landing/merge_areas.py reads them.
AREA = re.compile(r"[a-z][a-z0-9-]*")
BRANCH = re.compile(rf"merge/({AREA.pattern}(?:\+{AREA.pattern})*)/.+")
DOCS = "\n\nDocs: docs/infra/merging.md#merge-tasks"


def areas(text: str) -> list[str]:
    """--areas: merge areas, comma-separated, each kept once and in order."""
    names = list(dict.fromkeys(name.strip() for name in text.split(",")))
    if not all(AREA.fullmatch(name) for name in names):
        raise argparse.ArgumentTypeError("expected merge areas, comma-separated, such as lean,graph")
    return names


def add_parser(subparsers: argparse._SubParsersAction) -> None:
    raw = argparse.RawDescriptionHelpFormatter
    merge = subparsers.add_parser(
        "merge", help="merge tasks, for maintainers: hold areas, queue approved pull requests", formatter_class=raw,
        description="Land approved pull requests under a merge task." + DOCS)
    actions = merge.add_subparsers(dest="action", required=True)

    holders = actions.add_parser(
        "list", help="each merge area's holder, as the in-progress list last saw it", formatter_class=raw,
        description="Each merge area's holder, as the in-progress list last saw it; preflight decides, live." + DOCS)
    holders.add_argument("--json", action="store_true", help="print JSON for agents")
    picker.add_data_arguments(holders)
    holders.set_defaults(handler=lambda args: picker.merge_tasks(picker.load_data(args.data)[1], args.json))

    acquire = actions.add_parser(
        "acquire", help="open a merge task holding --areas", formatter_class=raw,
        description="Open a merge task holding --areas, from a new branch merge/<areas>/<your login>-<UTC time>.\n"
        "Run it from a clean checkout of upstream main." + DOCS)
    acquire.add_argument("--areas", required=True, type=areas,
                         help="the merge areas to hold, comma-separated, such as lean,graph")
    acquire.set_defaults(handler=acquire_areas)

    ready = actions.add_parser(
        "batch-ready", help="the ready-to-merge pull requests, the longest waiting first", formatter_class=raw,
        description="The ready-to-merge pull requests, the longest waiting first; with --areas, only those whose\n"
        "changed paths all lie in the areas." + DOCS)
    ready.add_argument("--areas", type=areas,
                       help="only those whose changed paths all lie in these areas, comma-separated")
    ready.add_argument("--json", action="store_true", help="print JSON for agents")
    picker.add_data_arguments(ready)
    ready.set_defaults(handler=batch_ready)

    enqueue = actions.add_parser(
        "enqueue", help="run main's preflight on each pull request, which queues it if READY", formatter_class=raw,
        description="Run main's preflight --enqueue on each pull request in order, from a clean checkout of upstream\n"
        "main: its gates, and its write with your GitHub token (GH_TOKEN, else GITHUB_TOKEN, else gh's login), are\n"
        "main's, not autoform's." + DOCS)
    enqueue.add_argument("prs", nargs="+", type=picker.positive, metavar="PR", help="the pull requests to queue")
    enqueue.add_argument("--merge-task", required=True, type=picker.positive, metavar="T",
                         help="your merge task's pull request")
    enqueue.set_defaults(handler=enqueue_prs)

    release = actions.add_parser(
        "release", help="close your merge task: it then holds nothing, for good", formatter_class=raw,
        description="Close your open merge task: it then holds nothing, for good." + DOCS)
    release.add_argument("merge_task", type=picker.positive, metavar="T", help="your merge task's pull request")
    release.set_defaults(handler=release_areas)


def main_checkout() -> Path:
    """The checkout the command runs in, which must be upstream main as just fetched, with no tracked file changed:
    the merge commands read main's .github/merge-areas.json and run main's scripts, never a branch's. Untracked files
    do not count, as `python3 -I` imports none of them."""
    root = github.checkout()
    main = github.fetch_main(root)
    if github.git(root, "rev-parse", "HEAD") != main:
        raise Failure(f"HEAD is not upstream main ({main[:12]}): run this from a clean checkout of main kept for it "
                      "(`git merge --ff-only FETCH_HEAD` updates one that is behind)")
    if github.git(root, "status", "--porcelain", "--untracked-files=no"):
        raise Failure("this checkout of main has changes (`git status`): run this from a clean one")
    return root


def check_areas(root: Path, names: list[str]) -> None:
    """Failure unless each of *names* is an area main's .github/merge-areas.json names, or `other`."""
    try:
        known = {*json.loads((root / ".github" / "merge-areas.json").read_text(encoding="utf-8"))["areas"], "other"}
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise Failure(f".github/merge-areas.json cannot be read: {error}") from None
    unknown = [name for name in names if name not in known]
    if unknown:
        raise Failure(f"main's .github/merge-areas.json names no area {', '.join(unknown)}; it names "
                      f"{', '.join(sorted(known))}")


def batch_ready(args: argparse.Namespace) -> int:
    """The ready-to-merge pull requests, the longest waiting first; with --areas, only those whose changed paths all
    lie in the areas. That is a cheap filter (atlas-merge-task step 3): preflight checks the paths again, live, with
    the merges that landing makes."""
    if args.areas:
        root = main_checkout()
        check_areas(root, args.areas)
    progress = picker.load_data(args.data)[1]
    ready = picker.ready_to_merge(progress)
    if args.areas:
        ready = [number for number in ready if inside(root, args.areas, number)]
    return picker.merge_tasks(progress, args.json, ready)


def inside(root: Path, held: list[str], number: int) -> bool:
    """Whether every path pull request *number* changes (`gh pr diff --name-only`) lies in the *held* areas, as main's
    scripts/landing/merge_areas.py places it; one that changes no path lies in any. A note says why one is left out:
    the areas of its other paths, or why its paths could not be listed."""
    try:
        paths = github.gh("pr", "diff", str(number), "--name-only")
    except Failure as failure:
        print(f"note: #{number} left out: {picker.shown(failure)}", file=sys.stderr)
        return False
    if not paths.strip():
        return True
    done = subprocess.run(["python3", "-I", "scripts/landing/merge_areas.py", *held, "--"], cwd=root, input=paths,
                          capture_output=True, text=True, check=False)
    if done.returncode not in (0, 1):
        raise Failure(f"merge_areas.py: {done.stderr.strip() or f'exit status {done.returncode}'}")
    if done.returncode == 1:
        others = sorted({line.rpartition("\t")[2] for line in done.stdout.splitlines()})
        print(f"note: #{number} left out: it changes paths in {', '.join(others)} too", file=sys.stderr)
    return done.returncode == 0


def acquire_areas(args: argparse.Namespace) -> int:
    """Open a merge task (atlas-merge-task step 2): an empty commit on main's tree, pushed, never forced, to upstream
    itself as `merge/<area>[+<area>...]/<login>-<UTC time>`, and a draft pull request from that branch."""
    root = main_checkout()
    check_areas(root, args.areas)
    branch = f"merge/{'+'.join(args.areas)}/{github.login()}-{datetime.now(timezone.utc):%Y%m%dT%H%M%SZ}"
    commit = github.git(root, "commit-tree", "HEAD^{tree}", "-p", "HEAD", "-m", "Merge task")
    github.git(root, "push", "--quiet", f"{github.UPSTREAM}.git", f"{commit}:refs/heads/{branch}")
    try:
        number = github.pr_number(github.gh(
            "pr", "create", "--draft", "--base", "main", "--head", branch, "--title",
            f"Merge task: {' '.join(args.areas)}", "--body", "docs/infra/merging.md#merge-tasks"))
    except Failure as failure:
        raise Failure(f"{failure} ({branch} is pushed, with no pull request)") from None
    print(f"Opened merge task #{number} from {branch}: {picker.pr_url(number)}")
    print("It holds its areas only if no earlier live merge task names one of them: preflight decides, live, at each "
          "enqueue, once GitHub's search lists the task (about a minute).")
    return 0


def enqueue_prs(args: argparse.Namespace) -> int:
    """Check and queue each pull request in order with main's `preflight.py N --merge-task T --enqueue`, which queues
    it only if READY, its output going to the terminal; then a summary. A wrapper: preflight's gates, and its write
    with your GitHub token (GH_TOKEN, else GITHUB_TOKEN, else gh's login), are main's, not autoform's. Exit status 1
    is NOT READY or a refused enqueue; any other but 0 (queued) means preflight could not check it, and the run stops
    there."""
    root = main_checkout()
    queued: list[int] = []
    refused: list[int] = []
    stop = None
    for number in args.prs:
        sys.stdout.flush()  # this command's lines before preflight's
        try:
            status = subprocess.run(["python3", "-I", "scripts/landing/preflight.py", str(number), "--merge-task",
                                     str(args.merge_task), "--enqueue"], cwd=root, check=False).returncode
        except OSError as error:
            stop = f"python3 could not run ({error})"
            break
        if status not in (0, 1):
            stop = f"preflight gave no verdict on #{number} (exit status {status})"
            break
        (refused if status else queued).append(number)
    print(f"Queued: {listed(queued)}")
    if refused:
        print(f"Not queued (NOT READY or refused; preflight says why above): {listed(refused)}")
    if stop is not None:
        print(f"error: {stop}; not checked: {listed(args.prs[len(queued) + len(refused):])}", file=sys.stderr)
    return 0 if len(queued) == len(args.prs) else 1


def listed(numbers: list[int]) -> str:
    return " ".join(f"#{number}" for number in numbers) or "none"


def release_areas(args: argparse.Namespace) -> int:
    """Close merge task T, which must be an open pull request of yours from a merge task's branch, as main's
    scripts/landing/merge_areas.py reads one (BRANCH, each area one main's .github/merge-areas.json names): it then
    holds nothing, for good, and what it queued stays in the queue."""
    root = main_checkout()
    me = github.login()
    task = github.gh_json("pr", "view", str(args.merge_task), "--json", "state,author,headRefName")
    branch = str(task.get("headRefName")) if isinstance(task, dict) else ""
    found = BRANCH.fullmatch(branch)
    if found is None:
        raise Failure(f"#{args.merge_task} is not a merge task: its branch {branch} is not "
                      "merge/<area>[+<area>...]/<suffix>")
    try:
        check_areas(root, found[1].split("+"))
    except Failure as failure:
        raise Failure(f"#{args.merge_task} is not a merge task: {failure}") from None
    author = str((task.get("author") or {}).get("login"))
    if author.casefold() != me.casefold():
        raise Failure(f"#{args.merge_task} is {author}'s merge task, not yours ({me})")
    if task.get("state") != "OPEN":
        raise Failure(f"merge task #{args.merge_task} is {str(task.get('state')).lower()} already")
    github.gh("pr", "close", str(args.merge_task))
    print(f"Closed merge task #{args.merge_task}: it holds nothing now, for good; what it queued stays in the queue.")
    return 0
