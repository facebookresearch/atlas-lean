# INTERSECTION GRAPH FOR SEGMENTS ON A GRID is NP-complete

The decision problem INTERSECTION GRAPH FOR SEGMENTS ON A GRID belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERSECTION GRAPH FOR SEGMENTS ON A GRID belongs to NP](part-03/intersection-graph-for-segments-on-agrid-4-2.md), and [SAT reduces to INTERSECTION GRAPH FOR SEGMENTS ON A GRID](part-03/sat-dec-poly-many-one-red-intersection-g-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTERSECTION GRAPH FOR SEGMENTS ON A GRID as a decision problem](intersection-graph-for-segments-on-agrid-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERSECTION GRAPH FOR SEGMENTS ON A GRID belongs to NP](part-03/intersection-graph-for-segments-on-agrid-4-2.md)
- [SAT reduces to INTERSECTION GRAPH FOR SEGMENTS ON A GRID](part-03/sat-dec-poly-many-one-red-intersection-g-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND46] INTERSECTION GRAPH FOR SEGMENTS ON A GRID, p. 219, crediting F. Gavril, "Some NP-complete problems on graphs", Proceedings of the 11th Conference on Information Sciences and Systems, Johns Hopkins University, Baltimore (1977), 91-95 (transformation from 3-PARTITION).
