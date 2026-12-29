"""`autoform board status`: the work in progress, from the in-progress list (docs/infra/work-in-progress.md).

The list counts the open pull requests per stage, with their median age in it, the takeovers and each merge area's
holder; --mine lists your own pull requests and those whose review you claimed, with their stage and whose move it
is. It reads the same file as the picker and the control board, and writes nothing.
"""

from __future__ import annotations

import argparse
import json
import sys
from datetime import datetime, timezone

from . import github, picker

# Whose move each stage is when `waiting_on` names no login, as the control board says it
# (docs/infra/work-in-progress.md#stages).
MOVER = {stage: mover for mover, stages in (
    ("the author", ("in-work", "awaiting-author")),
    ("maintainers", ("merging", "needs-maintainer", "ready-to-merge")),
    ("another pull request", ("awaiting-dependency",)),
    ("the reviewer", ("ongoing-review",)),
    ("any reviewer", ("awaiting-review",)),
) for stage in stages}


def add_parser(subparsers: argparse._SubParsersAction) -> None:
    board = subparsers.add_parser(
        "board", help="the work in progress: pull requests by stage, and yours",
        description="The work in progress, from the in-progress list.\n\nDocs: docs/infra/work-in-progress.md",
        formatter_class=argparse.RawDescriptionHelpFormatter)
    actions = board.add_subparsers(dest="action", required=True)
    status = actions.add_parser(
        "status", help="count the open pull requests by stage; --mine lists yours",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        description="Count the open pull requests by stage, with the takeovers and each merge area's holder; --mine\n"
        "lists your pull requests and the reviews you hold.\n\nDocs: docs/infra/work-in-progress.md")
    status.add_argument("--mine", action="store_true", help="list your pull requests and the reviews you claimed")
    status.add_argument("--login", type=picker.login_argument, help="your GitHub login (default gh's account)")
    status.add_argument("--json", action="store_true", help="print JSON for agents")
    picker.add_data_arguments(status)
    status.set_defaults(handler=board_status)


def board_status(args: argparse.Namespace) -> int:
    progress = picker.load_data(args.data)[1]
    login = (args.login or github.login()) if args.mine else None
    now = datetime.now(timezone.utc)
    age = now - picker.moment(progress["indexed_through"])
    for note in picker.freshness(progress, age):
        print(f"note: {note}", file=sys.stderr)
    report = {"indexed_through": progress["indexed_through"], "in_progress_age_minutes": int(age.total_seconds() // 60),
              "stats": progress.get("stats"), "merge_tasks": picker.merge_holders(progress, now)}
    if login:
        report.update(login=login, mine=yours(progress, login))
    # The JSON is ASCII and the text shows the list's strings through picker.shown: nothing downloaded reaches the
    # terminal unescaped.
    print(json.dumps(report, indent=2) if args.json else "\n".join(text(progress, report)))
    return 0


def yours(progress: dict, login: str) -> list[dict]:
    """The open pull requests *login* opened (as author) or whose live review they hold (as reviewer), longest in
    their stage first, each with its stage, whose move it is (`waiting_on`) and its address."""
    me = login.casefold()
    found = []
    for row in sorted(progress["rows"], key=lambda row: (row["since"], row["pr"])):
        review = row.get("review")
        if isinstance(row.get("author"), str) and row["author"].casefold() == me:
            role = "author"
        elif isinstance(review, dict) and isinstance(review.get("claimed_by"), str) \
                and review["claimed_by"].casefold() == me:
            role = "reviewer"
        else:
            continue
        found.append({"number": row["pr"], "role": role, "stage": row["stage"], "since": row["since"],
                      "waiting_on": row["waiting_on"], "url": picker.pr_url(row["pr"])})
    return found


def text(progress: dict, report: dict) -> list[str]:
    """*report* for people, a line each."""
    stats = report["stats"]
    lines = [f"Work in progress as of {picker.shown(report['indexed_through'])} (in-progress.json is "
             f"{report['in_progress_age_minutes']} min old), by stage:"]
    if stats is None:
        lines.append("  unknown (the in-progress list was written before its stats)")
    else:
        for stage in picker.STAGES:
            median = stats["median_age_hours"].get(stage)
            lines.append(f"  {stage:<20}{picker.shown(stats['count'].get(stage)):>5}"
                         + ("" if median is None else f"  median {picker.shown(median)} h in stage"))
        lines.append(f"Can be taken over: {picker.shown(stats.get('takeover'))}")
    lines += picker.holder_lines(progress, report["merge_tasks"])
    if "mine" in report:
        me = report["login"]
        lines.append(f"Yours ({me}), longest in their stage first:" if report["mine"]
                     else f"Yours ({me}): no open pull request you opened, and no review you hold.")
        for row in report["mine"]:
            who = ", ".join("you" if str(name).casefold() == me.casefold() else picker.shown(name)
                            for name in row["waiting_on"]) or MOVER[row["stage"]]
            lines.append(f"  #{row['number']} {row['stage']} since {picker.shown(row['since'])} ({row['role']}), "
                         f"waiting on {who}: {row['url']}")
    return lines
