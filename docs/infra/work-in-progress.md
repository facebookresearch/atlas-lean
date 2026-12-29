# Work in progress

`in-progress.json.gz` indexes every open PR's claims, stage and next mover
without per-PR GitHub queries; the
[job list](../contributing/picking-work.md#the-job-list) lists ready work, and
merged work leaves both.

## What it holds

Public, no token needed:
`https://github.com/facebookresearch/atlas-lean/releases/download/work-data/in-progress.json.gz`.
Header: `indexed_through` (time through which GitHub was read), `tasks_commit`
(commit of the job list used), `built_at`, `cursor`,
`pending`, `legacy_open`, `merge_tasks`, `required_checks` and `stats`. Rows:
one per open PR (plus PRs merged since that commit), holding GitHub metadata
only (never titles, bodies or comments):

```json
{"pr": 53081, "author": "neelsomani", "draft": false, "base": "main",
 "head": "0dc6f382…", "created": "2026-12-14T20:30:00Z", "updated": "2026-12-14T23:33:00Z",
 "pushed": "2026-12-14T20:30:00Z", "claims": {"tasks": ["af_…"], "nodes": []},
 "reviewers": [{"login": "akiezun", "claimed": "2026-12-14T21:02:00Z", "acted": "2026-12-14T23:33:00Z",
                "verdict": "changes_requested", "at": "0dc6f382…"}],
 "checks_failed": [], "checks_pending": false, "checks_missing": [], "conflict": false, "queued": false,
 "labels": ["stage:awaiting-author"],
 "stage": "awaiting-author", "since": "2026-12-14T23:33:00Z", "waiting_on": ["neelsomani"],
 "review": {"claimed_by": "akiezun", "verdict": "changes_requested", "at": "0dc6f382…"},
 "lapsed": false, "author_acted": "2026-12-14T20:30:00Z", "takeover": false, "taken_over_by": null}
```

Key fields (indexing details in `scripts/graph/work_in_progress.py`):

- Full commit SHAs; `reviewers` holds each claimant's first claim, last
  comment/verdict, verdict and commit (`review` is `null` with no live claim);
  `pushed` is head committer date clamped to `[created, updated]`; `base` is
  `main` or `other`; `lapsed` flags a draft's claims; `queued` means in merge
  queue; `labels` are GitHub stage labels; `verified_at` is last read time;
  merged rows keep only `pr`, `author`, `created`, `merged`, `claims`;
  pre-cutover PRs may carry `legacy` claims.
- `required_checks`: the `context` and `app` for each rule read on `main`;
  `app: null` means any app, and a null list means the rules were unreadable.
- A never-closed PR from a [merge-task branch](merging.md#merge-tasks)
  has `merge_task: {"areas": [...]}` and claims no tasks. Header `merge_tasks`
  maps each area to its earliest live candidate (`pr`, `author`, `since` when
  opened), or `null`. The snapshot does not check write access.
- `author_acted`: last author push, comment or review reply, no earlier than
  the last 20 comments and reviews can establish. A claiming `awaiting-author`
  PR is offered for [takeover](../contributing/picking-work.md#picking-a-task)
  after **its author** has been silent seven days. Until taken over it reserves
  all its tasks. `taken_over_by` is the first other author's PR, open
  or merged since the job-list commit, claiming any of them; the original then
  holds none and is no longer offered.
- `stats`: per-stage count and median hours in that stage, measured from
  `since` at `indexed_through` (`null` for an empty stage), plus the number
  of takeovers.

## Claiming a review

- Comment `Review claim` as the first line, or post a verdict review (approval
  or change request; Comment reviews claim nothing). Either claims every later
  head until the reviewer stops. `autoform review claim N` posts the comment;
  `autoform review submit` posts a verdict review.
- Read comments and reviews before claiming: recent claims may not yet be in
  the list. `autoform review claim` reads them, and claims nothing while
  another reviewer holds the review or while a push the list has not read
  renews earlier claims.
- A claim lapses after 24 hours without action while waiting on the claimant
  (new head, reply, failed check); anyone eligible may comment to take over.
  Because the list cannot read replies, it clocks from the later of an
  unreviewed head and the claimant's last comment/verdict, then passes to the
  next live claim.

## Stages

Each open PR has one stage, the first that applies:

| Stage | Meaning | Waiting on |
| --- | --- | --- |
| `merging` | Live merge task, or in GitHub's merge queue | maintainers |
| `in-work` | Draft, or lapsed merge task (author closes it) | author |
| `awaiting-dependency` | Base not `main`, or `merge_after` another PR | another PR |
| `awaiting-author` | Head change request, failed required check, or conflict | author |
| `needs-maintainer` | Held or blocked on a maintainer-only step (`cut.json`), or approved with a missing, cancelled or action-required required check | maintainers |
| `ready-to-merge` | Counting exact-head approval, no failed check, every required check has run | maintainers |
| `ongoing-review` | Live review claim, no verdict at head | reviewer |
| `awaiting-review` | Ready, unclaimed | any eligible reviewer |

Here an approval counts when at the head from a `.github/CODEOWNERS` login
other than the author (the same file names onboarded authors; preflight decides
live landing: [Who may approve](merging.md#who-may-approve)). `since` is stage
entry time; a task inherits its claiming PR's stage (free if unclaimed);
`waiting_on` lists logins only (empty for maintainers, any reviewer or another
PR); `conflict` is GitHub's `CONFLICTING` (`UNKNOWN` = none); merge-queue entry
may appear on the next read.

Each run reads `main`'s [required checks](github-ci.md#required-checks).
For the stage table, a check has run if its results passed, were skipped or
are still running. `checks_missing` names nonfailed checks without that
evidence, including absent, stale, cancelled or action-required results and
an expected status. Cancellation or required action does not start the
author's takeover clock: a maintainer starts or approves the missing run.

A row read against other rules, or while the rules are unreadable, has
`checks_missing: null` and is never `ready-to-merge`. Drop a failure if its
own rule changed; a failure retained while rules were unreadable clears when
they can be read again.

`cut.json` (published in `work-data` by the maintainers' landing route) records
holds and merge-after orders GitHub cannot show:

```json
{"schema": "atlas-cut/v1", "updated": "2026-12-15T12:00:00Z", "holds": [456],
 "merge_after": [{"pr": 789, "after": [790, 791]}]}
```

`holds` are `needs-maintainer`; `merge_after` keeps a PR
`awaiting-dependency` while one of `after` is open. Other keys than `schema`
and `updated` may be left out; a malformed file is ignored, with a warning.

## Stage labels

GitHub labels `stage:<stage>`, such as `stage:awaiting-review`, mirror stages
for filtering (`in-work` drafts carry none). Only scheduled runs sync them
(while `WORK_DATA_LABELS` is `true`, rate-bounded, most actionable and oldest
first, so they can lag). Nothing reads labels to compute stages; later runs
revert hand edits. Runs add or remove no other label, not even
`stage:ongoing-work`, which is set by hand.

## Source of truth

Truth is GitHub state, `cut.json` and the build of `main`. The list is a cache
and labels a display: neither is hand-edited or decides landing—live
[merge-task checks](merging.md#merge-tasks) do.

## How CI builds it

`.github/workflows/work-data.yml` builds every 15 minutes, after each job-list
update and on demand (maintainer verdict/claim tools trigger it at once);
nothing runs on pull-request, issue or comment events. A read-only job keeps
only the `Tasks:`, `Nodes:` and `Review claim` lines and the areas named by a
head branch. It checks every id against the job list and every area against
`main`'s `.github/merge-areas.json`. The publish job can upload only checked
output; the label job can write only stage labels.

## Freshness

Lags GitHub by up to about 15 minutes plus scheduling delay (`indexed_through`
gives age; see [picker freshness](../contributing/picking-work.md#freshness)).
Failed runs catch up on the next run.

## The control board

`https://facebookresearch.github.io/atlas-lean/board.html` (built by
`scripts/graph/control_board.py`) shows open PRs by stage, reviewer, author and
search. It reads the two files mirrored by `work-data.yml` onto the parentless,
non-building branch `work-data-files`. In a terminal, `autoform board status`
counts the open PRs by stage, with the takeovers and each merge area's holder;
`--mine` lists your PRs and the reviews you hold.
