---
name: atlas-fleet-overhead-budgets
description: Overhead budgets with tripwires for the ATLAS review fleet. Use before adding or changing any gate, rule, check or review step, and whenever a fleet metric crosses a tripwire.
---

# Keep review-fleet overhead within budget

The owner's words:

> For 1., put skills to make sure we do not get into fleet operational overhead too often. We should be able to improve the harness automatically. Let's also make sure that we do not overly gate on review, review should be relatively fast.

## Budgets

The fleet orchestrator measures these every hour.

| Metric | Budget |
| --- | --- |
| Verdicts per lane-hour | ≥ 4 |
| Checker runs per verdict | ≤ 2 |
| Redo or re-check share | ≤ 15% |
| Manager handovers per hour, fleet-wide | ≤ 10 |
| Sessions spawned per verdict | ≤ 4 |
| Median claim-to-verdict time | ≤ 60 min |

## Rules

- When a tripwire fires: remove steps, never add them; name the step removed, its cost and the metric it should move.
- Every new gate or rule states its cost (runs or minutes per verdict) and how its catches are counted, and expires 72 h after it starts unless it shows real catches.
- Security-owner controls are out of scope: they stay until the security owner retires them.

## Fixed exceptions (never sampled, never removed by a tripwire)

1. Security tooling: any pull request changing build or agent surfaces (`.github/`, `scripts/`, `autoform/`, `website/hooks/` and `website/mkdocs.yml`, lakefile, lake-manifest or toolchain files, `AGENTS.md`, `CLAUDE.md`, `.agents/`, `.claude/`) always gets two independent checkers and is never sampled.
2. Publisher, policy, key, relay and kit changes keep their full gates (independent security review, tool reviewers, the landing go-ahead, and a copy to the security owner) and are never sampled.
