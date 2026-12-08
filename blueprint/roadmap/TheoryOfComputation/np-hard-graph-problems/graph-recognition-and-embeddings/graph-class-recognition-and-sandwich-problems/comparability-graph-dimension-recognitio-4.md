# COMPARABILITY GRAPH DIMENSION RECOGNITION is NP-complete

For every natural number $d \ge 3$, the decision problem RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST $d$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d belongs to NP for every fixed d ≥ 3](comparability-graph-dimension-recognitio-4-2.md), and [SAT reduces to RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d, for every fixed d ≥ 3](sat-dec-poly-many-one-red-comparability.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d as a decision problem](comparability-graph-dimension-recognitio-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d belongs to NP for every fixed d ≥ 3](comparability-graph-dimension-recognitio-4-2.md)
- [SAT reduces to RECOGNITION OF COMPARABILITY GRAPHS OF POSET DIMENSION AT MOST d, for every fixed d ≥ 3](sat-dec-poly-many-one-red-comparability.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036.
- W. T. Trotter, J. I. Moore and D. P. Sumner, "The dimension of a comparability graph", Proceedings of the American Mathematical Society 60 (1976), 35-38, doi:10.1090/S0002-9939-1976-0417001-6 (the dimension of a poset depends only on its comparability graph).
- ISGCI, class "comparability graphs of dimension d posets" (gc_907), problem Recognition.
