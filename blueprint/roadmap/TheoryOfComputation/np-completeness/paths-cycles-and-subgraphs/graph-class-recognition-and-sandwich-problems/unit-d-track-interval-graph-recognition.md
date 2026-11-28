# UNIT d-TRACK INTERVAL GRAPH RECOGNITION is NP-complete for every fixed `d ≥ 2`

For every `d : ℕ` with `2 ≤ d`, the decision problem [UNIT d-TRACK INTERVAL GRAPH RECOGNITION](unit-multi-track-interval-recognition-de.md) at `d` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT d-TRACK INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](unit-multi-track-interval-recognition-me.md), and [SAT reduces to UNIT d-TRACK INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](sat-dec-poly-many-one-red-unit-multi-tra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unit Multi Track Interval Recognition Dec](unit-multi-track-interval-recognition-de.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT d-TRACK INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](unit-multi-track-interval-recognition-me.md)
- [SAT reduces to UNIT d-TRACK INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](sat-dec-poly-many-one-red-unit-multi-tra.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Jiang (2013); Ardévol Martínez, Rizzi, Sikora and Vialette (2025), Section 1.
