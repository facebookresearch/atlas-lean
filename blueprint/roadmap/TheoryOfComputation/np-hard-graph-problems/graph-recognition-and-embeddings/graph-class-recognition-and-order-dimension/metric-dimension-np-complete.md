# METRIC DIMENSION is NP-complete

The decision problem METRIC DIMENSION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [METRIC DIMENSION belongs to NP](part-01/metric-dimension-mem-np.md), and [SAT reduces to METRIC DIMENSION](part-01/sat-dec-poly-many-one-red-metric-dimensi-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Metric Dimension Dec](metric-dimension-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [METRIC DIMENSION belongs to NP](part-01/metric-dimension-mem-np.md)
- [SAT reduces to METRIC DIMENSION](part-01/sat-dec-poly-many-one-red-metric-dimensi-3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT61] METRIC DIMENSION (an unpublished result of the authors).
- S. Khuller, B. Raghavachari, and A. Rosenfeld, "Landmarks in graphs", Discrete Applied Mathematics 70 (1996), 217-229, doi:10.1016/0166-218X(95)00106-2 (a published proof).
