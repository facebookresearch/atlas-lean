---
name: atlas-harness-retrospective
description: Six-hourly retrospective that finds the top overhead sources in the ATLAS review fleet and ships fixes as normal reviewed changes. Use on the scheduled run or when a budget tripwire fires.
---

# Review the harness every six hours

Run this on the six-hourly schedule, or when a budget in
[atlas-fleet-overhead-budgets](../atlas-fleet-overhead-budgets/SKILL.md)
trips.

Run on a session timer, never an Automation.

1. Inputs: the last six hourly budget reports, the metrics hub's figures, and
   a sample of lane journals and audit digests.
2. Name the top 3 overhead sources (time or runs spent without catches).
3. For each, choose a fix that removes or merges steps, with the metric it
   should move.
4. Ship each fix as a normal change (builder → independent review → landing); fixes that touch the fixed exceptions in [atlas-fleet-overhead-budgets](../atlas-fleet-overhead-budgets/SKILL.md) (build or agent surfaces, publisher/policy/key/relay/kit changes) take the full review those exceptions require.
5. Retire procedural rules or gates (process steps that cost runs or time) older than 72 h with no real catches. Where an older rule states no cost, estimate it. Content-integrity rulings, security-owner controls and the fixed exceptions are never retired by this step.
6. Record date, numbers, top 3, fixes and retirements, and report to the
   orchestrator.
