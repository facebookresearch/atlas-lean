# GRID INTERSECTION GRAPH RECOGNITION is NP-complete

The decision problem GRID INTERSECTION GRAPH RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRID INTERSECTION GRAPH RECOGNITION belongs to NP](grid-intersection-graph-recognition-mem.md), and [SAT reduces to GRID INTERSECTION GRAPH RECOGNITION](sat-dec-poly-many-one-red-grid-intersect.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [GRID INTERSECTION GRAPH RECOGNITION as a decision problem](grid-intersection-graph-recognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [GRID INTERSECTION GRAPH RECOGNITION belongs to NP](grid-intersection-graph-recognition-mem.md)
- [SAT reduces to GRID INTERSECTION GRAPH RECOGNITION](sat-dec-poly-many-one-red-grid-intersect.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Kratochvíl, "A special planar satisfiability problem and a consequence of its NP-completeness", Discrete Applied Mathematics 52(3) (1994), 233-252, doi:10.1016/0166-218X(94)90143-0 (abstract: NP-completeness "of recognizing several classes of intersection graphs of geometric objects in the plane, including grid intersection graphs").
- definition of grid intersection graphs as in I. Ben-Arroyo Hartman, I. Newman and R. Ziv, "On grid intersection graphs", Discrete Mathematics 87 (1991), 41-52, doi:10.1016/0012-365X(91)90069-E, and S. Chaplick, S. Felsner, U. Hoffmann and V. Wiechert, "Grid intersection graphs and order dimension", Order 35 (2018), 363-391, doi:10.1007/s11083-017-9437-0, Section 1.1.
