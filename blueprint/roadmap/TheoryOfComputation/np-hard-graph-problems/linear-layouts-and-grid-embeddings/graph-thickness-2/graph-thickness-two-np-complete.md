# GRAPH THICKNESS 2 is NP-complete

The decision problem GRAPH THICKNESS 2 belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH THICKNESS 2 belongs to NP](graph-thickness-two-mem-np.md), and [SAT reduces to GRAPH THICKNESS 2](sat-dec-poly-many-one-red-graph-thicknes.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH THICKNESS 2 as a decision problem](graph-thickness-two-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH THICKNESS 2 belongs to NP](graph-thickness-two-mem-np.md)
- [SAT reduces to GRAPH THICKNESS 2](sat-dec-poly-many-one-red-graph-thicknes.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN3].
- A. Mansfield, "Determining the thickness of graphs is NP-hard", Mathematical Proceedings of the Cambridge Philosophical Society 93 (1983), 9-23, doi:10.1017/S030500410006028X.
