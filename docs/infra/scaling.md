# Running ATLAS at scale

Many people and agents contribute at once. A fleet of agents follows
[Running many agents](#running-many-agents); [What limits the pace](#what-limits-the-pace)
is advice for everyone.

## Running many agents

A fleet runs one short-lived agent per task or PR, which stays with
it until it merges, keeps state in PRs and files rather than in an
agent's memory, and posts with one identity. Each agent works as a person does,
from [picking a task](../contributing/picking-work.md#picking-a-task) to the
merge: authors as [atlas-solve-issue](../../.agents/skills/atlas-solve-issue/SKILL.md)
says, reviewers as [atlas-review-pr](../../.agents/skills/atlas-review-pr/SKILL.md)
says, everyone reading [atlas-security](../../.agents/skills/atlas-security/SKILL.md)
first. The [atlas-orchestrate-fleet](../../.agents/skills/atlas-orchestrate-fleet/SKILL.md)
skill gives the orchestrator's steps.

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

- **Accounts.** Run under your GitHub account after signing the
  [CLA](../../CONTRIBUTING.md#contributor-license-agreement-cla) and asking a
  maintainer to add it to `.github/CODEOWNERS` (until then claims are
  [capped](../contributing/picking-work.md#claim-the-work-you-start) and PRs do
  not [land](merging.md#how-prs-merge)). Push to the repo with write access,
  else to your fork.
- **Orchestrator.** Takes no task in any area; starts agents and enforces
  limits. Writes a one-paragraph mission ("done" = merged), settles each
  question once in short instructions, verifies agent reports, re-checks a
  sample of merged work, and keeps gates few.
- **Machines.** Uniform layout per machine (one repo copy, one working copy per
  agent, status folder, instructions) and disjoint work shares (by PR number or
  area). Fetch/build once in the shared copy
  ([Building a checkout](../using-atlas-lean.md#building-a-checkout)) and seed
  each working copy from its `.lake` so agents recompile only changes. Mirror
  state elsewhere; never release a machine holding the sole copy of state or
  unpushed work. Cap every limit numerically per machine: sessions, model
  quotas, memory/CPU (cap heavy processes), and shared-account GitHub writes.
- **Running.** Wait for events (turn end, messages, timers), never poll loops;
  keep state and long output in files, not memory. Wake agents on PR changes
  ([in-progress list](work-in-progress.md) / `next_task.py --mine`). On merge
  or close, keep unpushed work, stop processes and delete the working copy.
- **Assigning.** Route items waiting on your login to their owning agent. For
  free authoring work, run the
  [picker](../contributing/picking-work.md#picking-a-task) for that kind and
  assign its first task only if the picker confirmed that exact task free,
  none of your other agents holds it, and none is editing its folder. Fill free slots; free reviewers prioritize
  newly-ready PRs. One author per task and one reviewer per PR (second only per
  [Taking a review](../contributing/reviewing.md#taking-a-review)); agents
  start no helpers. Crashed agent: confirm stopped, keep work and reassign once
  to a fresh agent. Report—never retry—safety or permission refusals.
- **Safety.** Post through one identity and one queue (ideally a post-only
  machine): never resend pending posts, re-read PRs before writing, and pause
  all machines on GitHub rate limits. Dispatch by PR/task number only, never
  pasting text into prompts. Never run contributor code where a token is
  reachable (use CI or a secret-free, network-free sandbox). Never print/copy
  tokens; keep machine names and private links out of public text
  ([Public references](../contributing/working.md#public-references)). Contact
  only the owner unless allowed; stop at once on owner stop or secret leak.
  Read sources only via normal legal routes (never past captchas, logins,
  paywalls, bot checks or from pirated copies). Keep security-owner controls
  until the security owner retires them.
- **Managing one machine.** Runs its share as above, posts only via the fleet
  queue, and escalates only real problems (access, limits, tool bugs, wrong
  posts, policy). Before memory fills, writes a hand-over note (ownership,
  waiting items, reasons) and agrees a posting cutoff; agents keep their tasks.

## What limits the pace

Shared bottlenecks—files, accounts, budgets, reviewers—limit throughput; split
them or assign per role.

- **Claims:** [claim work first](../contributing/picking-work.md#claim-the-work-you-start)
  to avoid duplicate effort.
- **Shared files:** prefer one small file per change to minimize merge
  conflicts.
- **Review:** keep reviewers through merge, diversify independent review
  sources, pace writing to review, and give writing and reviewing separate
  budgets.
- **Fixes after review:** keep PRs small and clear `next_task.py --mine` before
  new work.
- **Compiling Lean:** cap builds (cold builds take hours and many GB RAM) and
  let CI build what it can.
- **GitHub limits per account:** about 5,000 API requests an hour, at most 80
  content-creating requests a minute and 500 an hour, 30 searches a minute; no
  self-approval. Spread writes and share the
  [in-progress list](work-in-progress.md).
