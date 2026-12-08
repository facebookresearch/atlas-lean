# GRAPH MOTION PLANNING is NP-complete

The decision problem GRAPH MOTION PLANNING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH MOTION PLANNING belongs to NP](graph-motion-planning-mem-np.md), and [SAT reduces to GRAPH MOTION PLANNING](sat-dec-poly-many-one-red-graph-motion-p.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRAPH MOTION PLANNING as a decision problem](graph-motion-planning-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRAPH MOTION PLANNING belongs to NP](graph-motion-planning-mem-np.md)
- [SAT reduces to GRAPH MOTION PLANNING](sat-dec-poly-many-one-red-graph-motion-p.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. H. Papadimitriou, P. Raghavan, M. Sudan and H. Tamaki, "Motion planning on a graph", in *Proceedings 35th Annual Symposium on Foundations of Computer Science*, IEEE (1994), 511-520, doi:10.1109/SFCS.1994.365740 (the problem; NP-complete even for planar graphs).
- G. Călinescu, A. Dumitrescu and J. Pach, "Reconfigurations in graphs and grids", SIAM Journal on Discrete Mathematics 22 (2008), 124-138, doi:10.1137/060652063 (Section 1 records the result: "The problem has been shown to be NP-complete even for planar graphs").
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MINIMUM GRAPH MOTION PLANNING.
