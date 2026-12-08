# COCOMPARABILITY INTERVAL DIMENSION RECOGNITION is NP-complete

For every natural number $d \ge 3$, the decision problem COCOMPARABILITY INTERVAL DIMENSION RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION AT MOST `d` belongs to NP for every fixed `d ≥ 3`](part-01/cocomparability-interval-dimension-recog-3-2.md), and [SAT reduces to RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION AT MOST `d` for every fixed `d ≥ 3`](part-01/sat-dec-poly-many-one-red-cocomparabilit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Cocomparability Interval Dimension Recognition Dec](cocomparability-interval-dimension-recog-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION AT MOST `d` belongs to NP for every fixed `d ≥ 3`](part-01/cocomparability-interval-dimension-recog-3-2.md)
- [SAT reduces to RECOGNITION OF CO-COMPARABILITY GRAPHS OF POSETS OF INTERVAL DIMENSION AT MOST `d` for every fixed `d ≥ 3`](part-01/sat-dec-poly-many-one-red-cocomparabilit.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036.
- M. Habib, D. Kelly and R. H. Möhring, "Interval dimension is a comparability invariant", Discrete Mathematics 88 (1991), 211-229, doi:10.1016/0012-365X(91)90010-Y.
- H. L. Bodlaender, T. Kloks, D. Kratsch and H. Müller, "Treewidth and minimum fill-in on d-trapezoid graphs", Journal of Graph Algorithms and Applications 2(5) (1998), 1-23, doi:10.7155/jgaa.00008 (Theorem 14 and the remarks after it).
- ISGCI, class "co-comparability graphs of posets of interval dimension d" (gc_905), problem Recognition.
