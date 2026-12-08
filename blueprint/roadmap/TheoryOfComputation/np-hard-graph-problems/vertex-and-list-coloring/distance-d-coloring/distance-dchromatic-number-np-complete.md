# DISTANCE-d CHROMATIC NUMBER is NP-complete

For every natural number $d \ge 2$, the decision problem DISTANCE-$d$ CHROMATIC NUMBER belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DISTANCE-d CHROMATIC NUMBER (fixed d ≥ 2) belongs to NP](distance-dchromatic-number-mem-np.md), and [SAT reduces to DISTANCE-d CHROMATIC NUMBER (fixed d ≥ 2)](sat-dec-poly-many-one-red-distance-dchro.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DISTANCE-d CHROMATIC NUMBER as a decision problem](distance-dchromatic-number-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DISTANCE-d CHROMATIC NUMBER (fixed d ≥ 2) belongs to NP](distance-dchromatic-number-mem-np.md)
- [SAT reduces to DISTANCE-d CHROMATIC NUMBER (fixed d ≥ 2)](sat-dec-poly-many-one-red-distance-dchro.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3(2) (1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem DISTANCE-d CHROMATIC NUMBER.
- S. T. McCormick, "Optimal approximation of sparse Hessians and its equivalence to a graph coloring problem", Mathematical Programming 26(2) (1983), 153-171, doi:10.1007/BF02592052.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the case $d = 1$).
