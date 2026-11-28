# UNIT d-INTERVAL GRAPH RECOGNITION is NP-complete for every fixed `d ≥ 2`

For every `d : ℕ` with `2 ≤ d`, the decision problem [UNIT d-INTERVAL GRAPH RECOGNITION](unit-multiple-interval-recognition-dec.md) at `d` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT d-INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](unit-multiple-interval-recognition-mem-n.md), and [SAT reduces to UNIT d-INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](sat-dec-poly-many-one-red-unit-multiple.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unit Multiple Interval Recognition Dec](unit-multiple-interval-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT d-INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](unit-multiple-interval-recognition-mem-n.md)
- [SAT reduces to UNIT d-INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](sat-dec-poly-many-one-red-unit-multiple.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Ardévol Martínez, Rizzi, Sikora and Vialette (2025), Corollary 21.
