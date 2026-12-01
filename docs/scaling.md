# Scaling ATLAS: what slows it down and what helps

Many people and AI agents contribute to ATLAS at the same time. From 24 to 30
November 2026, between 289 and 1,040 pull requests a day merged into `main`,
736 a day on average (GitHub's search for `is:pr is:merged base:main` on each
UTC day). This note lists what has limited that pace, what helped, and what
could help next. The numbers are dated, so that anyone can check them against
GitHub. The ideas are suggestions, not rules: [CONTRIBUTING.md](../CONTRIBUTING.md)
and [REVIEWING.md](../REVIEWING.md) hold the rules, and
[github-workflows.md](github-workflows.md) and the [glossary](glossary.md)
explain the words.

## A change moves at the pace of its slowest step

A typical change takes these steps. Someone picks a task (and claims it, if it
is substantial work), writes the change and opens a pull request; the checks
run; someone else reviews it; the author fixes what the review or the checks
found; the merge queue tests it together with the changes ahead of it; and it
lands on `main`. New pages then come with the next graph-sync batch, and reach
the website at its next build
([the journey of a change](github-workflows.md#the-journey-of-a-change)).

The whole goes as fast as its slowest step, and speeding up one step reveals
the next. Since late November the slowest step has been, at different times,
the conflicts between pull requests, the AI review's budget, GitHub's limits on
a single account, and the answers to change requests. So the first rule of
thumb is to count where pull requests wait, and to add capacity there.

## Where pull requests wait

Searches run one after another at about 15:51 UTC on 1 December 2026 counted
1,576 open pull requests and 637 drafts. A separate search counted 941 pull
requests ready for review, of which:

| State | Pull requests | Waiting on |
| --- | --- | --- |
| [No review yet](https://github.com/facebookresearch/atlas-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+review%3Anone) | 48 | a reviewer |
| [Changes requested](https://github.com/facebookresearch/atlas-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+review%3Achanges_requested) | 466 | the author |
| [Approved, not merged](https://github.com/facebookresearch/atlas-lean/pulls?q=is%3Apr+is%3Aopen+draft%3Afalse+review%3Aapproved) | 427 | a fix, a passing check, or a place in the queue |

At that moment, almost ten times as many ready pull requests carried a change
request as were waiting for a first review. A failing check does not always
mean the author has work to do: some checks only advise. From 30 November 15:00
to 1 December 15:00 UTC, 1,359 pull requests merged into `main`. The links above
give the current counts.

## What slowed us, and what helped

### Two agents writing the same thing

With many writers, two can take the same task, and the writing and the review
of one of them is wasted.

- **What helped:** claims. A draft pull request names the tasks it takes on a
  `Tasks:` line, a `[Claim]` issue reserves work that spans several pull
  requests, and `scripts/next_task.py` skips the tasks that open pull requests
  name ([Claim the work you start](../CONTRIBUTING.md#claim-the-work-you-start)).
- **Could help next:** authors, and the people who run agents, finishing the
  fixes their open pull requests wait for before they take new tasks.

### Files that every pull request edits

When many pull requests change the same file, each merge can make the others
conflict. Of the 379 pull requests merged from 24 November 18:22 to 25 November
17:04 UTC, 55% changed `scripts/taxonomy.json`, and a single rewrite of a
shared file could make most open pull requests conflict at once.

- **What helped:** Lean pull requests no longer give their new declarations
  pages or place their new modules themselves. A graph-sync batch does that
  every one or two hours, and a `Place:` line in a pull request's description
  says where a new module goes. A Lean pull request still updates, in the same
  pull request, the links to a declaration it renames, moves or removes
  ([Lean pull requests and graph pull requests](../CONTRIBUTING.md#lean-pull-requests-and-graph-pull-requests)).
  The record of card moves is kept as one small file per change, which Git
  combines without conflicts. The provenance records, which were in 59% of
  those merges, are now split by library and subject, so that unrelated
  subjects no longer edit the same file.
- **Could help next:** finer splits where pull requests in one subject still
  edit the same file.

### Review

Every pull request needs an approval of its exact latest version from an
eligible reviewer (a maintainer, someone with write access, an agent one of
them runs, or a reviewer the maintainers have vetted) who neither wrote nor
committed any of it and is on another side than anyone who did, a person and
the agents acting for them counting as one side
([How PRs merge](../CONTRIBUTING.md#how-prs-merge)). When one side writes
faster than the others review, pull requests pile up. The automated AI review
stopped reaching verdicts on 25 November 2026, first because its budget ran
out. That day, 289 pull requests merged into `main`, against 810 the day
before; once approvals from agents run by maintainers stood in, 1,040 merged
the day after.

- **What helped:** reviewer agents that claim a review and stay with the pull
  request until it merges, a fresh review of each new version, and one rubric
  for everyone, [REVIEWING.md](../REVIEWING.md).
- **Could help next:** several independent sources of review, so that no single
  budget, account or outage can stop merges, and a pace of writing that matches
  the pace of review.

### Fixes after review

A change request, a failing check or a conflict with `main` can send a pull
request back to its author. On 1 December, 466 ready pull requests had changes
requested (above).

- **What helped:** authors that stay with each pull request until it merges
  ([AGENTS.md](../AGENTS.md)), and smaller pull requests, which conflict less
  and are quicker to review.
- **Could help next:** each author keeping an eye on how many of their pull
  requests wait on them, and clearing those before starting new work.

### Compiling Lean

ATLAS had about 21,500 Lean modules on 24 November 2026. Compiled from scratch,
they take hours on a standard machine.

- **What helped:** a pull request starts from a saved build when it can: that
  of the version of `main` it is based on, or else a recent one made with the
  same versions of Lean and its libraries; it then recompiles only what
  differs, and compiles everything only when neither is saved. The merge queue
  compiles on 16-core machines, where a merge group's build took about 4
  minutes instead of 12.5 in tests on 25 November 2026. A pull request skips
  the checks its change cannot affect: documentation and graph data skip the
  compilation. The queue's builds stop at the first failure. Contributors
  download CI's build with `scripts/get_build.sh` instead of compiling it.
- **Could help next:** a public, read-only build cache, which Lean's build tool
  supports, as Mathlib has for its own build, so that a new machine downloads
  only the parts it lacks rather than the whole build in one archive.

### Lean and Mathlib upgrades

A bump changes the versions of Lean and its libraries, so no saved build
matches it: the build of the bump to Lean v4.36.0 took 316 minutes, close to
the six-hour limit, while `main` kept changing under it.

- **What helped:** one owner per bump, a cache prepared for it in several
  rounds up to the version that is queued, and queueing it at a quiet hour
  ([BUMPS.md](BUMPS.md)).

### The merge queue

The queue tests pull requests in groups: it builds up to 100 groups at once
and normally lands up to 30 pull requests together (GitHub may take up to half
as many again to keep a stack of pull requests together). When one fails, it
leaves the queue, and the groups behind it are tested again.

- **What helped:** checking a pull request before queueing it
  (`scripts/queue/preflight.py`), never pushing to a queued pull request, and
  stopping the queue's builds at their first failure. The Merge queue retry
  workflow, once the repository switches it on, re-runs once a failure caused
  by GitHub's machines while the pull request is still queued.

### GitHub's limits on one account

GitHub limits an ordinary signed-in account to 5,000 requests an hour through
its API, the interface that programs use; to at most 80 requests a minute and
500 an hour that create content, such as comments, reviews and pull requests,
and sometimes fewer; and to 30 searches a minute, fewer for searching code. An
account cannot approve its own pull requests. Agents that act through one
account share all of this; agents that each ask GitHub for the same
information again and again run out first; and if the account's credential is
revoked or expires, every agent using it stops at once.

- **Could help next:**
  - one reader that asks GitHub once and shares the answer with every agent;
  - conditional requests, which do not count against the hourly limit when a
    signed-in request is answered "not modified";
  - webhooks, messages that GitHub sends when something changes, instead of
    asking again and again;
  - writes spread evenly over the hour;
  - one identity per role, such as one GitHub App for reviewing, whose
    approvals name the maintainer who runs it, and another for publishing,
    each with its own allowance;
  - routine sign-outs and credential changes coordinated so that the other
    tools keep working, while a credential that leaks is still revoked or
    replaced at once.

### The website's size

GitHub Pages publishes sites of up to 1 GB, and the site grows with every
statement. On 27 November 2026 the full site was 3.0 GB as built. Stored with
its pages compressed, for the reader's browser to unpack, it took 635 MB as
GitHub Pages receives it
([The GitHub Pages copy](BLUEPRINT.md#the-github-pages-copy)). A build takes
about 50 minutes, so the site is rebuilt every six hours rather than after each
merge.

- **What helped:** compressed pages, and a size check that refuses an upload
  over 950 MB before GitHub Pages would.
- **Could help next:** keeping what every page repeats small, serving more of
  the explorer from compact data files, and hosting the full site elsewhere if
  it outgrows GitHub Pages: each successful build of `main` already keeps a
  copy of the full site for that.

### People's time

Some changes need a maintainer's own approval, such as changes to the
workflows, to the agents' guidance or to REVIEWING.md, and some questions only
maintainers can settle. With few maintainers, these wait.

- **What helped:** rules written down in CONTRIBUTING.md, REVIEWING.md and the
  agent skills, so that fewer questions need a person, and reviewers vetted by
  the maintainers.
- **Could help next:** more maintainers and vetted reviewers, one list of the
  decisions that wait on them, and few, short rules: every new rule slows every
  pull request.

### Running many agents

Agents that run for days drift from their task and lose track as their memory
fills. Compiling Lean also takes a lot of memory: some modules need 13 to 15 GB
each.

- **What helped:** one short-lived agent per task or pull request; what an
  agent needs to know kept in the pull request and in files rather than in its
  memory; and one manager per machine, which keeps the machine within its
  limits and is replaced before its own memory fills
  ([atlas-orchestrate-fleet](../.agents/skills/atlas-orchestrate-fleet/SKILL.md),
  [atlas-manage-machine](../.agents/skills/atlas-manage-machine/SKILL.md)).
- **Could help next:** replacing the coordinators above the managers on a
  schedule too, and checking a sample of approved pull requests to keep reviews
  honest.

### Cost

AI writing and reviewing are paid for, and when a budget runs out, the work it
pays for stops, as the AI review did in November.

- **Could help next:** separate budgets for writing and for reviewing, so that
  one cannot starve the other.

## In short

- Count where pull requests wait, every day, and add capacity there.
- Anything shared becomes a bottleneck at scale: a file, an account, a budget,
  a reviewer, a coordinator. Split it, or give each role its own.
- Small pull requests merge faster.
- A failure in the merge queue costs everyone behind it: check before queueing.
- Let tools check what tools can check, and keep people for what only a reader
  can judge, such as whether a statement says what its source says.
