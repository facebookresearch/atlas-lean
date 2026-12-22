---
name: atlas-orchestrate-fleet
description: Use when you run a fleet of agents on ATLAS, or one machine of a fleet, rather than do the work yourself.
---

# Run a fleet of agents

Start and supervise agents within limits; take no task yourself. Read
[atlas-security](../atlas-security/SKILL.md) first, then follow
[Running many agents](../../../docs/infra/scaling.md#running-many-agents):

1. **Accounts:** sign the CLA, ask a maintainer to onboard your account, and
   choose the push target as [Accounts](../../../docs/infra/scaling.md#running-many-agents) directs.
2. **Setup & dispatch:** mission, machine layout/share/limits, event-driven
   waking and picker assignment (authors:
   [atlas-solve-issue](../atlas-solve-issue/SKILL.md); reviewers:
   [atlas-review-pr](../atlas-review-pr/SKILL.md)).
3. **Safety:** single posting queue/identity and all fleet safety rules (same
   page covers managing one machine).

## A first prompt

```text
Run a fleet of agents that contribute to
https://github.com/facebookresearch/atlas-lean for me, with my GitHub login,
as its atlas-orchestrate-fleet skill says: you start and supervise the agents
and do no task yourself. Keep four author agents working on one machine, with
one shared clone and one worktree per agent. Give each agent one task from the
picker, in a folder none of the others is editing; it follows
atlas-solve-issue from claim to merge, then a fresh agent takes the next task.
Every hour, wake the agents whose pull requests wait on me. Never approve or
merge, and ask me before anything outside the repository.
```
