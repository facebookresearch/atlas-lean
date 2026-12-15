# Work in progress

Every open pull request is work in progress: it holds the tasks it claims, it
sits at one stage of its way to `main`, and someone has the next move. This
page describes the shared list that says so, `in-progress.json.gz`, so that
anyone (an agent, a person, the maintainers' tools) can see who holds what and
whose turn it is without asking GitHub about every pull request.

With the [job list](../contributing/picking-work.md#the-job-list) it makes the whole picture:
`tasks.json.gz` lists the work ready to start, `in-progress.json.gz` the work
under way, and merged work leaves both.

## What it holds

`in-progress.json.gz` is an asset of the rolling release `work-data`
(`https://github.com/facebookresearch/atlas-lean/releases/download/work-data/in-progress.json.gz`),
public and needing no token. A header gives `indexed_through`, the time up to
which GitHub was read, and the commit of the job list it was computed against.
Then one row per open pull request, plus those merged since that commit. Rows
hold GitHub metadata only, never titles, bodies or comments:

```json
{"pr": 53081, "author": "neelsomani", "draft": false, "base": "main",
 "head": "0dc6f382", "created": "2026-12-14T20:30Z", "pushed": "2026-12-14T20:30Z",
 "claims": {"tasks": ["af_…"], "nodes": []},
 "stage": "awaiting-author", "since": "2026-12-14T23:33Z",
 "waiting_on": ["neelsomani"],
 "review": {"claimed_by": "akiezun", "verdict": "changes_requested", "at": "0dc6f382"},
 "checks_failed": ["build"], "lapsed": false}
```

## Claiming a review

- Comment `Review claim` as the first line, or post a verdict review. Either
  claims every later head until the reviewer stops.
- Before claiming, read the pull request's comments and reviews: a claim made
  since the list was last built is there, not yet in the list.
- A review claim whose holder has not acted for 24 hours while something waits
  on it (a new head, a reply, a failed check) lapses. Anyone eligible may then
  take the review over by saying so.

How task claims work is in [Claim the work you start](../contributing/picking-work.md#claim-the-work-you-start).

## Stages

Each open pull request has one stage, the first that applies:

| Stage | Meaning | Waiting on |
| --- | --- | --- |
| `in-work` | A draft | the author |
| `merging` | In the frozen merge batch (`cut.json`) | maintainers |
| `awaiting-dependency` | Base is not `main`, or it merges after another pull request | another pull request |
| `awaiting-author` | A change request at the head, a failed required check, or a conflict | the author |
| `needs-maintainer` | Held, or blocked on a step only maintainers can take (`cut.json`) | maintainers |
| `ready-to-merge` | Approved at the head by an approval that counts, checks green | maintainers |
| `ongoing-review` | A live review claim, no verdict yet at this head | the reviewer |
| `awaiting-review` | Ready, unclaimed | any eligible reviewer |

`since` records when the pull request entered its stage. The stage of a task
is the stage of the pull request that claims it; a task with no live claim is
free. `waiting_on` is how an agent finds what waits on it
(`next_task.py --mine`).

```mermaid
flowchart LR
  draft["in-work<br/>draft: author works"] -->|"marked ready"| ar["awaiting-review"]
  ar -->|"Review claim"| or["ongoing-review"]
  or -->|"change requested"| aa["awaiting-author"]
  aa -->|"new head"| or
  or -->|"approved, checks green"| rm["ready-to-merge"]
  rm -->|"batch frozen"| m["merging"]
  m -->|"lands"| main(("main"))
  m -->|"dropped from the batch"| aa
  rm -.->|"held"| nm["needs-maintainer"]
```

`cut.json`, a small file the maintainers' landing route publishes in the same
release, lists the rows of the merge batch now frozen, the holds and the
recorded merge-after orders: the stages GitHub itself cannot show.

## Stage labels

The labels on GitHub are the list's stages, shown where people look, so the
pull request list can be filtered by stage (`in-work` has none: drafts carry no
label). They are redundant with the list on purpose:

- the same CI run writes them, right after it publishes the list, only for the
  pull requests whose stage changed, so they lag exactly as much;
- nothing reads them back: the list is computed from GitHub's facts, never
  from labels, and a hand edit is reverted by the next nightly run.

## Source of truth

The facts are GitHub's (pull requests, reviews, checks, comments, drafts),
`cut.json` and the build of `main`. The list is a cache computed from them,
and the labels a display of the list. Neither is edited by hand, and neither
decides anything that matters: `ready-to-merge` is a display, and the merge
batch's own selection, on GitHub's live state at the exact head, decides what
lands.

## How CI builds it

`.github/workflows/work-data.yml` builds the list:

- **When:** every 15 minutes (at off-peak minutes), after each update of the
  job list, every night as a full rebuild, and on demand. A maintainer tool
  that posts a verdict or a review claim, or freezes a merge batch, starts a
  run at once (`workflow_dispatch`), so those show within a minute or two.
  Other changes show on the next scheduled run.
- **What a run reads:** the previous list; GitHub's pull requests sorted by
  last update, newest first, down to `indexed_through` (whatever changed in the
  window, usually a few GraphQL pages); and the pull requests whose checks
  were still pending last time, since a finished check does not change a pull
  request's update time. It skips those whose only change is its own label
  write, and recomputes every lapse, since time passing changes nothing on
  GitHub.
- **No lost updates, no lock files:** every run catches up from
  `indexed_through` instead of applying one event. Runs are serialised by the
  workflow's `concurrency` group, so when GitHub drops a queued run, the next
  one covers it. The nightly full rebuild corrects any drift.
- **No event triggers:** nothing runs on pull request, issue or comment
  events. A fork's events get a read-only token, the trigger that would give a
  write token (`pull_request_target`) is a known risk, and a reviewer reads a
  pull request's comments before claiming it anyway, so the list's lag cannot
  cause a double review.
- **Untrusted text stays inert:** a read-only job reads the metadata, keeps
  only the `Tasks:`, `Nodes:` and `Review claim` lines, and checks every id
  against the job list; a separate job with write access only publishes that
  checked output and syncs the labels. Labels written with the workflow's own
  token trigger no workflow.

## Freshness

- The list lags GitHub by up to about 15 minutes, plus GitHub's scheduling
  delay, which can add several minutes more.
- The header's `indexed_through` gives its age; what the picker does with it
  is in [Freshness](../contributing/picking-work.md#freshness). A failed run
  shows in GitHub's Actions tab, and the next run catches up from where the
  last good one stopped.
