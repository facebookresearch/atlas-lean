# UNIT d-INTERVAL GRAPH RECOGNITION is NP-complete

For every natural number $d \ge 2$, the decision problem UNIT d-INTERVAL GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT d-INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](part-02/unit-multiple-interval-recognition-mem-n.md), and [SAT reduces to UNIT d-INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](part-02/sat-dec-poly-many-one-red-unit-multiple.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unit Multiple Interval Recognition Dec](unit-multiple-interval-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT d-INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](part-02/unit-multiple-interval-recognition-mem-n.md)
- [SAT reduces to UNIT d-INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](part-02/sat-dec-poly-many-one-red-unit-multiple.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- V. Ardévol Martínez, R. Rizzi, F. Sikora and S. Vialette, "Recognizing unit multiple interval graphs is hard", Discrete Applied Mathematics 360 (2025), 258-274, doi:10.1016/j.dam.2024.09.011, Corollary 21 (arXiv:2309.11908; ISAAC 2023).
