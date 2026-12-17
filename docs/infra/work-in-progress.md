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
 "pushed": "2026-12-14T20:30:00Z", "claims": {"tasks": ["af_…"], "nodes": []}, "subjects": ["Biology"],
 "reviewers": [{"login": "akiezun", "claimed": "2026-12-14T21:02:00Z", "acted": "2026-12-14T23:33:00Z",
                "verdict": "changes_requested", "at": "0dc6f382…"}],
 "checks_failed": [], "checks_pending": false, "checks_missing": [], "conflict": false, "queued": false,
 "labels": ["awaiting-author"],
 "stage": "awaiting-author", "since": "2026-12-14T23:33:00Z", "waiting_on": ["neelsomani"],
 "review": {"claimed_by": "akiezun", "verdict": "changes_requested", "at": "0dc6f382…"},
 "lapsed": false, "author_acted": "2026-12-14T20:30:00Z", "takeover": false, "taken_over_by": null}
```

A run recomputes every stage from the rows alone, so they keep what that needs:
`updated`, the review claimants (`reviewers`: first claim, last comment or
verdict, verdict and its commit), `checks_pending`, `checks_missing`,
`conflict`, `queued` (in GitHub's merge queue) and the stage `labels` GitHub
showed. Heads are full commit ids; `base` is `main` or `other`; `review` is
`null` when no claim is live; `lapsed` concerns a draft's claims. GitHub's API
gives no push time, so `pushed` is the head commit's committer date, no earlier
than the creation and no later than the last update. A pull request opened
before the cutover may carry `legacy` claims. `subjects` are the subjects of
its claims, legacy ones included: the top folders of the graph, such as
`Biology`, of their nodes in the job list, derived again on each run, so a
row not read again follows the job list when it moves or drops a task; a row
an older list wrote may lack them. Each is a name of letters, digits and
underscores; `--check --tasks` also holds them to the job list, but only when
it is the one the list was built from (`tasks_commit`), since the publisher
may download a newer one. The header also gives `built_at`,
`cursor`, `pending`, `legacy_open`, `merge_tasks`, `required_checks` (the
checks `main`'s rules required as the run read them, each a `context` and the
`app` that must report it, `null` for any; `null` when the run could not read
them) and `stats`; rows also keep
`verified_at`, when they were last read; a merged row keeps `pr`, `author`,
`created`, `merged` and `claims`.

A pull request opened from a [merge task](merging.md#merge-tasks)'s branch,
and never closed, also has `merge_task`, `{"areas": [...]}`, the areas its
branch names; it claims no task. `merge_tasks` gives, for each merge area, its
holder, the earliest live merge task naming it (`{"pr", "author", "since"}`,
`since` being when it was opened), or `null`: candidates as of the run, which
asks no one's permissions; preflight decides, live, at each enqueue.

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
| `merging` | A live merge task, or in GitHub's merge queue | maintainers |
| `in-work` | A draft, or a lapsed merge task, which its author closes | the author |
| `awaiting-dependency` | Base is not `main`, or it merges after another pull request | another pull request |
| `awaiting-author` | A change request at the head, a failed required check, or a conflict | the author |
| `needs-maintainer` | Held, or blocked on a step only maintainers can take (`cut.json`); or approved with a required check that has not run, or whose run was cancelled or waits for an action, which a maintainer starts or approves | maintainers |
| `ready-to-merge` | Approved at the head by an approval that counts, no failed check, a run of every required check | maintainers |
| `ongoing-review` | A live review claim, no verdict yet at this head | the reviewer |
| `awaiting-review` | Ready, unclaimed | any eligible reviewer |

An approval counts when it is at the head and comes from a login that
`.github/CODEOWNERS` names, other than the author's; the same file names the
onboarded authors. The [required checks](github-ci.md#required-checks) are
those `main`'s rules require, read at every run, each judged as GitHub's merge
rules judge it: by its latest run at the head from the app the rules name, or,
if they name none, from any app, and by a commit status of the same name, which
must pass too; as a status names no app, it can only hold back a check pinned
to one, never stand in for its run. A required check has failed when that run
failed, timed out or could not start; pull requests skip four of the five, and
a skipped run passes, but an older run's failure at the head blocks until a
newer run replaces it. A cancelled run, almost never the author's doing (a
rebuilt merge queue, a maintainer's cancel), and one that needs an action, most
often a fork's run waiting for a maintainer's approval, have not failed: they
are no result, so they never make a pull request the author's or start the
takeover clock. A required check has run when its results passed, were skipped
or are still running, what GitHub's merge queue lets through or may yet;
without that (no result at all, a cancelled or stale run, one that needs an
action, or a status GitHub still expects) `checks_missing` names it. A row read
against other rules (an older list's), or while `main`'s rules cannot be read,
has `checks_missing` `null` and is never `ready-to-merge`: it is read again on
the next run if it is approved, or if it loses a failure. A failure goes when
its check's rule changed; when it was kept while the rules could not be read,
once they can be; and at once when a list from before the header kept it, since
such lists counted a cancelled run, or one that needs an action, as a failure.
GitHub may show a pull request's joining the merge queue only at its next read. A
conflict is GitHub's
`CONFLICTING` (`UNKNOWN` counts as none). `waiting_on` lists logins only, so it
is empty when the move is the maintainers', any reviewer's or another pull
request's.

`since` records when the pull request entered its stage. The stage of a task
is the stage of the pull request that claims it; a task with no live claim is
free. `waiting_on` is how an agent finds what waits on it
(`next_task.py --mine`).

[The workflow](../contributing/workflow.md) shows the path through these
stages, step by step.

`cut.json`, a small file the maintainers' landing route publishes in the same
release, lists the holds and the recorded merge-after orders: the stages
GitHub itself cannot show.

```json
{"schema": "atlas-cut/v1", "updated": "2026-12-15T12:00:00Z", "holds": [456],
 "merge_after": [{"pr": 789, "after": [790, 791]}]}
```

`holds` are `needs-maintainer`; `merge_after` keeps a pull request
`awaiting-dependency` while one of `after` is open. Keys other than `schema`
and `updated` may be left out, and a malformed file is ignored, with a warning
in the run's log.

## Stage labels

The labels on GitHub are the list's stages, shown where people look, so the
pull request list can be filtered by stage (`in-work` has none: drafts carry no
label). They are redundant with the list on purpose:

- only the scheduled runs write them, right after they publish the list, a
  bounded number of writes each (`LABEL_WRITES` in
  `scripts/graph/work_in_progress.py` says how many and why), the most
  actionable stages first (`merging`, `ready-to-merge`, `awaiting-author`, …)
  and the longest waiting first; later runs take the rest, so under heavy
  churn `awaiting-review` labels can lag with no bound;
- a refusal stops the writer, and the next scheduled run goes on; nothing reads
  the labels to compute a stage, and a later run reverts a hand edit;
- they are written only while the repository variable `WORK_DATA_LABELS` is
  `true`; a manual run cannot turn them on.

## Source of truth

The facts are GitHub's (pull requests, reviews, checks, comments, drafts),
`cut.json` and the build of `main`. The list is a cache computed from them,
and the labels a display of the list. Neither is edited by hand, and neither
decides anything that matters: `ready-to-merge` is a display, and a merge
task's own checks, on GitHub's live state at the exact head, decide what lands
([Merge tasks](merging.md#merge-tasks)).

## How CI builds it

`.github/workflows/work-data.yml` builds the list:

- **When:** every 15 minutes (at off-peak minutes), after each update of the
  job list, and on demand. A maintainer tool
  that posts a verdict or a review claim starts a run at once
  (`workflow_dispatch`), so those show within a minute or two.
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
  only the `Tasks:`, `Nodes:` and `Review claim` lines and the merge areas a
  head branch names, and checks every id against the job list and every area
  against `main`'s `.github/merge-areas.json`; a separate job with write access
  only publishes that checked output and syncs the labels. Labels written with
  the workflow's own token trigger no workflow.

## Freshness

- The list lags GitHub by up to about 15 minutes, plus GitHub's scheduling
  delay, which can add several minutes more.
- The header's `indexed_through` gives its age; what the picker does with it
  is in [Freshness](../contributing/picking-work.md#freshness). A failed run
  shows in GitHub's Actions tab, and the next run catches up from where the
  last good one stopped.

## The control board

The control board, `https://facebookresearch.github.io/atlas-lean/board.html`,
shows the list to people: who is reviewing what, whose pull requests wait on
their author and why, what is ready to merge or merging, each author's pull
requests by stage, and a search over them. The release's downloads allow no
cross-origin reads, so after each publish `work-data.yml` also puts the two
files it checked on the branch `work-data-files`, as one commit with no parent,
and the page reads them there through raw.githubusercontent.com; nothing builds
or runs on that branch. `scripts/graph/control_board.py` makes the page (the
website's build runs it); with `--out board.html` alone it embeds the release's
current files instead, a snapshot that needs no network.
