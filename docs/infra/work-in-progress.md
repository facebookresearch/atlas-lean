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
 "head": "0dc6f382…", "created": "2026-12-14T20:30:00Z", "updated": "2026-12-14T23:33:00Z",
 "pushed": "2026-12-14T20:30:00Z", "claims": {"tasks": ["af_…"], "nodes": []},
 "reviewers": [{"login": "akiezun", "claimed": "2026-12-14T21:02:00Z", "acted": "2026-12-14T23:33:00Z",
                "verdict": "changes_requested", "at": "0dc6f382…"}],
 "checks_failed": [], "checks_pending": false, "conflict": false, "labels": ["awaiting-author"],
 "stage": "awaiting-author", "since": "2026-12-14T23:33:00Z", "waiting_on": ["neelsomani"],
 "review": {"claimed_by": "akiezun", "verdict": "changes_requested", "at": "0dc6f382…"},
 "lapsed": false, "author_acted": "2026-12-14T20:30:00Z", "takeover": false, "taken_over_by": null}
```

A run recomputes every stage from the rows alone, so they keep what that needs:
`updated`, the review claimants (`reviewers`: first claim, last comment or
verdict, verdict and its commit), `checks_pending`, `conflict` and the stage
`labels` GitHub showed. Heads are full commit ids; `base` is `main` or
`other`; `review` is `null` when no claim is live; `lapsed` concerns a draft's
claims. GitHub's API gives no push time, so `pushed` is the head commit's
committer date, no earlier than the creation and no later than the last
update. A pull request opened before the cutover may carry `legacy` claims.
The header also gives `built_at`, `cursor`, `pending`, `legacy_open` and
`stats`; rows also keep `verified_at`, when they were last read; a merged row
keeps `pr`, `author`, `created`, `merged` and `claims`.

`author_acted` is when the author last pushed, commented or replied to a
review, never earlier than the list can prove from the last 20 comments and
reviews it reads. `takeover` is true for an `awaiting-author` pull request
that claims work and whose author has been silent for 7 days: anyone may take
it over by saying so on it and carrying its work over in a pull request of
their own, never on its branch, and the picker offers it before reviews and
new work ([Picking a task](../contributing/picking-work.md#picking-a-task)).
Its claims then yield: once a pull request by another author, open or merged
since the job list's commit, claims one of its tasks or nodes, it is taken
over (`taken_over_by`, the first such pull request), is no longer offered and
holds none of its tasks; until then its tasks are not free, and only its
takeover offers them. `stats`
counts the open pull requests per stage (`count`), gives their median age in
that stage in hours, from `since` as of `indexed_through`
(`median_age_hours`, `null` for an empty stage), and counts the takeovers
(`takeover`); the picker reads them to decide between reviews and new work.

## Claiming a review

- Comment `Review claim` as the first line, or post a verdict review (an
  approval or a change request: a Comment review cannot be told from a remark
  without reading it, so it claims nothing). Either claims every later head
  until the reviewer stops.
- Before claiming, read the pull request's comments and reviews: a claim made
  since the list was last built is there, not yet in the list.
- A review claim whose holder has not acted for 24 hours while something waits
  on it (a new head, a reply, a failed check) lapses. Anyone eligible may then
  take the review over by saying so. The list cannot read replies: it counts a
  head the holder has given no verdict on, from the later of that push and the
  holder's last comment or verdict, and the next live claim then holds.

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
| `ready-to-merge` | Approved at the head by an approval that counts, no failed check | maintainers |
| `ongoing-review` | A live review claim, no verdict yet at this head | the reviewer |
| `awaiting-review` | Ready, unclaimed | any eligible reviewer |

An approval counts when it is at the head and comes from a login that
`.github/CODEOWNERS` names, other than the author's; the same file names the
onboarded authors. A required check
([GitHub CI](github-ci.md#required-checks)) has failed when a result at the
head failed and none passed (a skipped run is finished, but passes nothing);
one still running holds nothing back. Pull
requests skip four of them, `repository integrity`, `build`, `check the graph`
and `source-diagnostics`, which run on `main` and in merge groups: a result of
one at a pull request's head, an old run's or a manual one's, counts as
nothing, neither failed nor passed. Only `guard` can fail a pull request; the
merge group runs the other four. A conflict
is GitHub's `CONFLICTING` (`UNKNOWN` counts as none). `waiting_on` lists logins
only, so it is empty when the move is the maintainers', any reviewer's or
another pull request's.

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
  or -->|"approved, no failed check"| rm["ready-to-merge"]
  rm -->|"batch frozen"| m["merging"]
  m -->|"lands"| main(("main"))
  m -->|"dropped from the batch"| aa
  rm -.->|"held"| nm["needs-maintainer"]
```

`cut.json`, a small file the maintainers' landing route publishes in the same
release, lists the rows of the merge batch now frozen, the holds and the
recorded merge-after orders: the stages GitHub itself cannot show.

```json
{"schema": "atlas-cut/v1", "updated": "2026-12-15T12:00:00Z",
 "frozen": [{"pr": 123, "head": "<40 hex digits>"}], "holds": [456],
 "merge_after": [{"pr": 789, "after": [790, 791]}]}
```

`frozen` rows are `merging` while their head is the one frozen, and none is
once `updated` is more than 12 hours old; `holds` are `needs-maintainer`;
`merge_after` keeps a pull request `awaiting-dependency` while one of `after`
is open. Keys other than `schema` and `updated` may be left out, and a
malformed file is ignored, with a warning in the run's log.

## Stage labels

The labels on GitHub are the list's stages, shown where people look, so the
pull request list can be filtered by stage (`in-work` has none: drafts carry no
label). They are redundant with the list on purpose:

- the scheduled runs write them, right after they publish the list, for every
  pull request whose stage labels, as last read, are not its stage's: at most
  90 writes per scheduled run (a write adds the stage's label, or removes
  another), one a second, four scheduled runs an hour and one writer at a
  time, so about 360 writes an hour, under GitHub's limit of about 500 for one
  token. A re-run of a scheduled run writes none;
- the order is `merging`, `ready-to-merge`, `awaiting-author`,
  `ongoing-review`, `needs-maintainer`, `awaiting-dependency`, then
  `awaiting-review`, then the drafts that lose theirs, the longest in its stage
  first, and later runs take the rest. The order is strict: while stages
  change faster than the writes allow, the last ones, `awaiting-review` above
  all, can lag with no bound on when they catch up;
- the writer reads each pull request's labels just before it writes and sends
  only what is still to change, so a write already made is never sent again,
  even by a run that planned from older labels. A refusal, such as a rate
  limit, stops it and fails its step with a warning. It also stops, its step
  passing with a notice, once GitHub's REST budget for the repository, which
  every workflow shares, falls below half. Either way the next scheduled run
  goes on;
- nothing reads them to compute a stage: the list is computed from GitHub's
  facts, never from labels, and a later scheduled run reverts a hand edit;
- they are written only while the repository variable `WORK_DATA_LABELS` is
  `true`; a manual run cannot turn them on.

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
  job list, and on demand. A maintainer tool
  that posts a verdict or a review claim, or freezes a merge batch, starts a
  run at once (`workflow_dispatch`), so those show within a minute or two.
  Other changes show on the next scheduled run.
- **What a run reads:** the previous list; GitHub's pull requests sorted by
  last update, newest first, down to `indexed_through` (whatever changed in the
  window, usually a few GraphQL pages); and the pull requests whose checks
  were still pending last time, since a finished check does not change a pull
  request's update time; and the rows least recently read (`verified_at`),
  enough that every row is read again about daily, within about 150 GraphQL
  points a run. It skips those whose only change is its own label write
  (every timeline event since the last run is a label event by the workflow's
  account, and the description was not edited), and recomputes every lapse,
  since time passing changes nothing on GitHub. When nothing changed, it
  publishes nothing.
- **No lost updates, no lock files:** every run catches up from
  `indexed_through` instead of applying one event. Each job has its own
  `concurrency` group, with one run going, one waiting and none cancelled, so
  when GitHub replaces a waiting job, the next run covers it. Reading every row
  again about daily corrects any drift. A first build, or a full pass started
  by hand, reads every open pull request over several runs, resuming from the
  header's `cursor`, and the picker warns until it ends; rows keep `since` and
  their first-claim times, which GitHub's last 20 comments may no longer show.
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
