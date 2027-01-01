"""`autoform task next|claim|release`: pick work, claim it with a draft pull request, give it up.

docs/contributing/picking-work.md is the specification. A claim is a draft pull request whose description names the
work on a `Tasks:` line (article ids, `af_...`) or a `Nodes:` line (graph node ids); `task claim` opens one through the
contributor's `gh`, after the picker's last check, and `task release` takes ids off such a pull request, closing a
draft when none is left.
"""

from __future__ import annotations

import argparse
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

from . import github, picker
from .picker import REPOSITORY, Failure

PICKING = "docs/contributing/picking-work.md"
# A claim line, as picker.CLAIM_LINE reads one, in a description as GitHub keeps it (lines end in "\n" or "\r\n"):
# its start, kind, items and end of line.
CLAIM_LINE = re.compile(r"^([ \t]*(Tasks|Nodes):)([^\r\n]*)(\r?\n|$)", re.MULTILINE)
# How many tasks and nodes the in-progress list counts in a pull request whose author .github/CODEOWNERS does not
# name: the first ones of its description (picking-work.md, "Outsiders' claims are capped").
OUTSIDER_CAP = 5


def add_parsers(actions: argparse._SubParsersAction) -> None:
    """`task next`, `task claim` and `task release`; `__main__` adds `list`, `nodes` and `context`."""
    raw = argparse.RawDescriptionHelpFormatter
    pick = actions.add_parser(
        "next", help="pick your next work: what waits on you, a takeover, a review or a free task", formatter_class=raw,
        description="Pick your next work. It writes nothing, unless --claim claims the first new task offered.\n\n"
        f"Docs: {PICKING}#picking-a-task")
    picker.add_arguments(pick)
    pick.set_defaults(handler=lambda args: picker.run(args, claim=lambda target: claim_ids(
        [target], data=args.data, claims=picker.claims_source(args))))

    claim = actions.add_parser(
        "claim", help="claim tasks with a draft pull request", formatter_class=raw,
        description="Check that each task is free, then open a draft pull request that claims them, from a new\n"
        f"branch of upstream main pushed to --remote.\n\nDocs: {PICKING}#claim-the-work-you-start")
    claim.add_argument("ids", nargs="+", metavar="ID", help="a task's article id (af_...) or a graph node's id")
    claim.add_argument("--title", help="the pull request's title (default: the first task's phase and node)")
    claim.add_argument("--branch", help="the branch to create (default: atlas/ and the first id)")
    claim.add_argument("--remote", default="origin",
                       help="where to push the branch: your fork, or upstream if you may push there (default origin)")
    picker.add_data_arguments(claim, claims=True)
    claim.set_defaults(handler=claim_tasks)

    release = actions.add_parser(
        "release", help="give up claimed tasks: take them off your pull request, closing a draft when none is left",
        formatter_class=raw,
        description="Take each ID off the claim lines of your open pull requests, or of --pr; a draft left claiming\n"
        f"nothing is closed.\n\nDocs: {PICKING}#claim-the-work-you-start")
    release.add_argument("ids", nargs="+", metavar="ID", help="a task's article id (af_...) or a graph node's id")
    release.add_argument("--pr", type=picker.positive, metavar="N", help="the pull request that claims them")
    picker.add_data_arguments(release)
    release.set_defaults(handler=release_tasks)


def claim_tasks(args: argparse.Namespace) -> int:
    made = claim_ids(args.ids, title=args.title, branch=args.branch, remote=args.remote, data=args.data,
                     claims=picker.claims_source(args))
    print(f"Claimed {', '.join(map(picker.shown, args.ids))} with draft #{made['pr']} {made['url']}; work on its "
          f"branch {picker.shown(made['branch'])}.")
    return 0


def claim_ids(ids: list[str], *, data: str, claims: str, title: str | None = None, branch: str | None = None,
              remote: str = "origin") -> dict:
    """Claim *ids* with one draft pull request and give back {"pr", "url", "branch"}. Failure, writing nothing, when
    one is not free (last_check), when they are more than the in-progress list would count for you (outsider_cap), or
    when the public-reference check finds something in what the claim publishes: its commit, branch, title and body.

    The claim goes through the contributor's own git and gh: an empty commit on upstream main, on a new branch made
    here, then pushed, create-only, where *remote* pushes (`git remote get-url --push`, the one address every step
    uses), and a draft pull request from it whose description is main's template with the claim lines. autoform never
    deletes a branch it pushed: one whose pull request cannot be created stays, for the contributor to use or delete.
    """
    ids = list(dict.fromkeys(ids))
    tasks = last_check(ids, data, claims)
    root = github.checkout()
    url = github.git(root, "remote", "get-url", "--push", "--", remote)
    pushed_to = github.REMOTE_URL.fullmatch(url)
    if pushed_to is None:
        raise Failure(f"--remote {remote} does not push to a GitHub repository: pass the remote of your fork")
    parts = (re.sub(r"[^A-Za-z0-9_-]+", "-", part).strip("-") for part in ids[0].split("/"))
    branch = github.git(root, "check-ref-format", "--branch", branch or "atlas/" + "/".join(filter(None, parts)))
    taken = f"the branch {branch} exists already where {remote} pushes"
    if any(line.endswith(f"\trefs/heads/{branch}")
           for line in github.git(root, "ls-remote", "--heads", url, branch).splitlines()):
        raise Failure(f"{taken}: name another with --branch")
    main = github.fetch_main(root)
    outsider_cap(root, main, ids)
    try:
        template = github.git(root, "show", f"{main}:.github/pull_request_template.md")
    except Failure:
        template = None
    body = description(template, [i for i in ids if i in tasks], [i for i in ids if i not in tasks])
    first = tasks.get(ids[0])
    title = title or (f"{first['phase']}: {first['node']}" if first else f"graph: {ids[0]}")
    commit = github.git(root, "commit-tree", f"{main}^{{tree}}", "-p", main, "-m", f"Claim {', '.join(ids)}")
    try:
        found = github.public_references(root, main, commit, {"branch": branch, "title": title, "body": body}, [main])
    except OSError as error:
        raise Failure(f"the public-reference check could not start: {error.strerror or error}") from None
    if found:
        raise Failure("the public-reference check found something in this claim's commit, branch, title or body (its "
                      "report is above), so nothing was claimed: docs/contributing/working.md#public-references")
    # Made here atomically (all zeros: no such branch, nor one it would clash with), then pushed create-only: only a new
    # branch there (`*`) is this claim's, not one that another push made meanwhile, even at the same commit (`=`, or
    # the lease's "stale info" at another).
    try:
        github.git(root, "update-ref", f"refs/heads/{branch}", commit, "0" * 40)
    except Failure as clash:
        raise Failure(f"the branch {branch} cannot be made here ({clash}): name another with --branch") from None
    lines, error = github.push(root, f"--force-with-lease=refs/heads/{branch}:", url, f"{commit}:refs/heads/{branch}")
    flag, summary = next(((line[0], line.split("\t")[-1]) for line in lines.splitlines()
                          if f"\t{commit}:refs/heads/{branch}\t" in line), ("", ""))
    if flag != "*":
        github.git(root, "update-ref", "-d", f"refs/heads/{branch}", commit)
        if flag == "=" or (flag == "!" and summary.endswith("(stale info)")):
            raise Failure(f"{taken}: name another with --branch")
        why = "; ".join(filter(None, (summary, error)))
        raise Failure(f"the push of {branch} where {remote} pushes failed ({why}), so nothing was claimed")
    upstream = f"{pushed_to[1]}/{pushed_to[2]}".casefold() == REPOSITORY.casefold()
    head = branch if upstream else f"{pushed_to[1]}:{branch}"
    try:
        number = github.pr_number(github.gh("pr", "create", "--draft", "--base", "main", "--head", head,
                                            "--title", title, "--body-file", "-", stdin=body))
    except Failure as failure:
        raise Failure(f"{failure} ({branch} is pushed where {remote} pushes, and kept here, with no pull request "
                      "unless gh made one all the same: open one from it, or delete it)") from None
    return {"pr": number, "url": picker.pr_url(number), "branch": branch}


def last_check(ids: list[str], data: str, claims: str) -> dict[str, dict]:
    """The job list's tasks, by id, once the picker's last check passed: each id is a task or a graph node of the job
    list that neither the in-progress list nor claims-public.json.gz holds, and that one GitHub search, among the pull
    requests updated since the list was built, finds free. Failure, with the reason, when one is not, and when either
    list cannot be trusted for a claim: the picker only notes an in-progress list more than six hours old, or a
    claims-public.json.gz it cannot read, but a claim made from them could take what is held."""
    jobs, progress = picker.load_data(data)
    if datetime.now(timezone.utc) - picker.moment(progress["indexed_through"]) > picker.REFUSE:
        raise Failure("the in-progress list is more than six hours old, so its claims cannot be trusted for a claim; "
                      "try again later")
    notes: list[str] = []
    elsewhere = picker.held_elsewhere(claims, notes)
    if elsewhere is None:
        raise Failure(f"no claims-public.json.gz read from {claims}, so a claim could take a task taken without a pull "
                      "request; try again later, or pass --claims")
    tasks = {task["id"]: task for task in jobs["tasks"]}
    nodes = {node["id"] for node in jobs["nodes"]}
    held = picker.claimed(progress)[0]
    token, _, github_notes = picker.github_token()
    for note in notes + github_notes:
        print(f"note: {picker.shown(note)}", file=sys.stderr)
    for item in ids:
        if item not in tasks and item not in nodes:
            raise Failure(f"{item} is neither a task (af_...) nor a graph node of the job list")
        if item in held or item in elsewhere:
            raise Failure(holder(item, progress))
    for item in ids:
        status = picker.search(token, item, progress["indexed_through"]) if token else "no token"
        if status == "claimed":
            raise Failure(f"{item} is claimed by an open pull request that the in-progress list does not show yet")
        if status != "free":
            raise Failure(f"{item} could not be checked on GitHub ({status}), so nothing was claimed")
    return tasks


def holder(item: str, progress: dict) -> str:
    """Why *item* is not free: the pull request of its earliest live claim in the in-progress list, as picker.claimed
    counts claims, else claims-public.json.gz."""
    rows = [row for row in progress["rows"] + progress["merged"] if not row.get("lapsed")
            and not row.get("taken_over_by") and any(item in ids for ids in picker.row_claims(row).values())]
    if not rows:
        return f"{item} is held, as claims-public.json.gz says ({PICKING}#picking-a-task)"
    row = min(rows, key=lambda row: (row["created"], row["pr"]))
    state = (", merged since the job list was built" if "merged" in row
             else ", which can be taken over" if row.get("takeover") else "")
    return f"{item} is held by #{row['pr']}{state} ({PICKING}#picking-a-task)"


def outsider_cap(root: Path, main: str, ids: list[str]) -> None:
    """Failure when *ids* are more than OUTSIDER_CAP and main's .github/CODEOWNERS does not name you (gh's login), as
    the in-progress list would then count only the first ones."""
    if len(ids) <= OUTSIDER_CAP:
        return
    try:
        owners = github.git(root, "show", f"{main}:.github/CODEOWNERS")
    except Failure:
        owners = ""
    named = {word[1:].casefold() for line in owners.splitlines() for word in line.split("#", 1)[0].split()[1:]
             if word.startswith("@") and picker.LOGIN.fullmatch(word[1:])}
    login = github.login()
    if login.casefold() not in named:
        raise Failure(f"{login} is not named in .github/CODEOWNERS, so a pull request of yours claims only its first "
                      f"{OUTSIDER_CAP} tasks and nodes: claim at most {OUTSIDER_CAP} at once ({PICKING}, \"Outsiders' "
                      "claims are capped\")")


def description(template: str | None, task_ids: list[str], node_ids: list[str]) -> str:
    """A claim's pull request description: main's template with the claim lines as plain lines right before its
    `Graph:` line outside HTML comments (or first, when it has none), or the claim lines alone without a template. A
    node id holding a comma has a line of its own, the only way the in-progress list reads it whole."""
    lines = [("Tasks", task_ids), ("Nodes", [i for i in node_ids if "," not in i])] + [
        ("Nodes", [i]) for i in node_ids if "," in i]
    claim = "".join(f"{kind}: {', '.join(items)}\n" for kind, items in lines if items)
    if template is None:
        return claim
    plain = picker.HTML_COMMENT.sub(lambda comment: re.sub(r"[^\n]", " ", comment[0]), template)
    graph = re.search(r"^Graph:", plain, re.MULTILINE)
    at = graph.start() if graph else 0
    return template[:at] + claim + template[at:]


def release_tasks(args: argparse.Namespace) -> int:
    """`autoform task release`: take each ID off the claim lines of your open pull requests (or of --pr) that claim
    it, as the in-progress list reads them, closing a draft left claiming nothing; an ID none of them claims is an
    error, once the others are released."""
    ids = list(dict.fromkeys(args.ids))
    jobs = picker.load_data(args.data)[0]
    known = {task["id"] for task in jobs["tasks"]}, {node["id"] for node in jobs["nodes"]}
    pulls = yours(args.pr)
    released: set[str] = set()
    for pull in pulls:
        named = [item for item in ids if item in picker.claim_ids(pull["body"], *known)]
        if named:
            unclaim(pull, named, *known)
            released.update(named)
    left = [item for item in ids if item not in released]
    if left:
        where = f"#{args.pr} does not claim" if args.pr else "no open pull request of yours claims"
        more = "; only your latest 100 were read: name the one with --pr" if len(pulls) == 100 else ""
        raise Failure(f"{where} {', '.join(left)}{more}")
    return 0


def yours(number: int | None) -> list[dict]:
    """Your open pull requests, each {"number", "body", "url", "isDraft"}, or the one *number* names, which must be
    yours and open."""
    if number is None:
        return github.gh_json("pr", "list", "--author", "@me", "--state", "open", "--json", "number,body,url,isDraft",
                              "--limit", "100")
    pull = github.gh_json("pr", "view", str(number), "--json", "number,body,url,isDraft,state,author")
    if pull["state"] != "OPEN" or pull["author"]["login"].casefold() != github.login().casefold():
        raise Failure(f"#{number} is not an open pull request of yours")
    return [pull]


def unclaim(pull: dict, ids: list[str], tasks: set[str], nodes: set[str]) -> None:
    """Take *ids* off *pull*'s claim lines, leaving the rest of its claim exactly as the in-progress list read it; a
    draft that would claim nothing else is closed instead, its branch kept, and a pull request ready for review is
    never closed or left claiming nothing."""
    body = without(pull["body"], set(ids), nodes)
    left = picker.claim_ids(body, tasks, nodes)
    if left != picker.claim_ids(pull["body"], tasks, nodes) - set(ids):
        raise Failure(f"#{pull['number']}: autoform cannot take {', '.join(ids)} off its description and keep the rest "
                      "of its claim as it is: edit it by hand")
    if not left and not pull["isDraft"]:
        raise Failure(f"#{pull['number']} is ready for review and would claim nothing: stopping is no reason to close "
                      "it (docs/contributing/workflow.md#stay-with-it-until-it-merges)")
    names, url = ", ".join(map(picker.shown, ids)), picker.shown(pull["url"])
    if left:
        github.gh("pr", "edit", str(pull["number"]), "--body-file", "-", stdin=body)
        print(f"Released {names} from #{pull['number']} {url}.")
    else:
        github.gh("pr", "close", str(pull["number"]), "--comment", f"Released {', '.join(ids)}")
        print(f"Released {names}: closed #{pull['number']} {url}, which claims nothing else; its branch stays.")


def without(body: str, ids: set[str], nodes: set[str]) -> str:
    """*body* with *ids* taken off its claim lines outside HTML comments, read as picker.claim_ids reads them against
    the job list's *nodes*, every other byte as it was. A `Tasks:` line keeps its other items; a `Nodes:` line gives
    way to one line for each node it still names, since nodes joined by commas can read as another node; a line left
    with none goes, with its end of line; an HTML comment on a claim line stays, with whatever follows it."""
    comments = [match.span() for match in picker.HTML_COMMENT.finditer(body)]
    parts, at = [], 0
    for line in CLAIM_LINE.finditer(body):
        start, kind, value, end = line.groups()
        if any(begin <= line.start() < stop for begin, stop in comments):
            continue
        cut = value.find("<!--")
        value, tail = (value, "") if cut < 0 else (value[:cut], value[cut:])
        whole = value.strip().strip("`").strip()
        if kind == "Tasks":
            items = re.findall(r"[^\s,]+", value)
            kept = [item for item in items if item.strip("`") not in ids]
            texts = [(", " if "," in value else " ").join(kept)] if kept else []
        else:
            items = [whole] if whole in nodes else [
                item.strip().removeprefix("`").removesuffix("`").strip() for item in value.split(",")]
            kept = [item for item in items if item not in ids]
            texts = [item for item in kept if item in nodes]
        if len(kept) == len(items):
            continue
        lead, trail = value[:len(value) - len(value.lstrip())], value[len(value.rstrip()):]
        rows = [start + lead + text for text in texts] or ([start + lead] if tail else [])
        if rows:
            rows[-1] += (trail if texts else "") + tail
        parts += [body[at:line.start()], (end or "\n").join(rows) + end if rows else ""]
        at = line.end()
    return "".join(parts) + body[at:]
