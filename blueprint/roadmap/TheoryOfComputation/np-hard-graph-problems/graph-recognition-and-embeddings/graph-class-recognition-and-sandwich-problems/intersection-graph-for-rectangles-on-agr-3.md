# INTERSECTION GRAPH FOR RECTANGLES ON A GRID is NP-complete

The decision problem INTERSECTION GRAPH FOR RECTANGLES ON A GRID belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERSECTION GRAPH FOR RECTANGLES ON A GRID belongs to NP](intersection-graph-for-rectangles-on-agr-3-2.md), and [SAT reduces to INTERSECTION GRAPH FOR RECTANGLES ON A GRID](sat-dec-poly-many-one-red-intersection-g.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTERSECTION GRAPH FOR RECTANGLES ON A GRID as a decision problem](intersection-graph-for-rectangles-on-agr-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERSECTION GRAPH FOR RECTANGLES ON A GRID belongs to NP](intersection-graph-for-rectangles-on-agr-3-2.md)
- [SAT reduces to INTERSECTION GRAPH FOR RECTANGLES ON A GRID](sat-dec-poly-many-one-red-intersection-g.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND46] INTERSECTION GRAPH FOR SEGMENTS ON A GRID, p. 219 (comment: "The analogous problem, which asks if `G` is the intersection graph for a set of rectangles on an `M × N` grid, is also NP-complete [Gavril, 1977a]"), crediting F. Gavril, "Some NP-complete problems on graphs", Proceedings of the 11th Conference on Information Sciences and Systems, Johns Hopkins University, Baltimore (1977), 91-95.
