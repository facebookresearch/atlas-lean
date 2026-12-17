# Running ATLAS at scale

Many people and agents contribute at once. These are suggestions, not rules:
the [contributing guides](../README.md#contributing) and
[merging](merging.md) hold the rules.

## Running many agents

Run them as a fleet, as the
[atlas-orchestrate-fleet](../../.agents/skills/atlas-orchestrate-fleet/SKILL.md)
skill says: one short-lived agent per task or pull request, which stays with it
until it merges; state kept in pull requests and files rather than in an
agent's memory; one identity that posts. Each agent then works as a person
does, from [picking a task](../contributing/picking-work.md#picking-a-task)
to the merge.

```mermaid
flowchart TD
  owner["Owner"] --> orch["Orchestrator"]
  orch -->|"a share of the work"| machine["Managing one machine"]
  machine -.->|"real problems only"| orch
  list["In-progress list"] -.->|"whose move"| machine
  machine -->|"starts, wakes"| author["Author agents<br/>atlas-solve-issue"]
  machine -->|"starts, wakes"| reviewer["Reviewer agents<br/>atlas-review-pr"]
  author --> queue["Fleet posting queue<br/>shared GitHub identity"]
  reviewer --> queue
```

## What limits the pace

Anything shared becomes a bottleneck: a file, an account, a budget, a reviewer.
Split it, or give each role its own.

- **Claims.** Two agents writing the same thing waste both; claim work before
  you start it
  ([Claim the work you start](../contributing/picking-work.md#claim-the-work-you-start)).
- **Shared files.** A file that every pull request edits makes each merge
  conflict with the others; prefer one small file per change.
- **Review.** Reviewers that stay with a pull request until it merges, and
  several independent sources of review, keep merges going when one stops.
  Write at the pace of review, and give writing and reviewing separate budgets.
- **Fixes after review.** Keep pull requests small, and clear what waits on
  you (`next_task.py --mine`) before taking a new task.
- **Compiling Lean.** A build from scratch takes hours and some modules need
  many gigabytes of memory: cap each build, and let CI build what it can.
- **GitHub's limits on one account.** About 5,000 API requests an hour, at
  most 80 content-creating requests a minute and 500 an hour, and 30 searches a
  minute; an account cannot approve its own pull requests. Spread writes over
  the hour and share one reader: the
  [in-progress list](work-in-progress.md) reads every open pull request once
  for everyone.
