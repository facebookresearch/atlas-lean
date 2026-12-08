# UNIT d-TRACK INTERVAL GRAPH RECOGNITION is NP-complete

For every natural number $d \ge 2$, the decision problem UNIT d-TRACK INTERVAL GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT d-TRACK INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](part-02/unit-multi-track-interval-recognition-me.md), and [SAT reduces to UNIT d-TRACK INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](part-02/sat-dec-poly-many-one-red-unit-multi-tra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Unit Multi Track Interval Recognition Dec](unit-multi-track-interval-recognition-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT d-TRACK INTERVAL GRAPH RECOGNITION belongs to NP for every fixed `d ≥ 2`](part-02/unit-multi-track-interval-recognition-me.md)
- [SAT reduces to UNIT d-TRACK INTERVAL GRAPH RECOGNITION for every fixed `d ≥ 2`](part-02/sat-dec-poly-many-one-red-unit-multi-tra.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Jiang, "Recognizing d-interval graphs and d-track interval graphs", Algorithmica 66 (2013), 541-563, doi:10.1007/s00453-012-9651-5; recorded in V. Ardévol Martínez, R. Rizzi, F. Sikora and S. Vialette, "Recognizing unit multiple interval graphs is hard", Discrete Applied Mathematics 360 (2025), 258-274, doi:10.1016/j.dam.2024.09.011, Section 1 (arXiv:2309.11908).
