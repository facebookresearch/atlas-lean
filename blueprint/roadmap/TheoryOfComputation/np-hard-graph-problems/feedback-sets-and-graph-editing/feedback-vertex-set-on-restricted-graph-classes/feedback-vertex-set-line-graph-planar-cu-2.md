# FEEDBACK VERTEX SET ON LINE GRAPHS OF PLANAR CUBIC BIPARTITE GRAPHS is NP-complete

The decision problem FEEDBACK VERTEX SET ON LINE GRAPHS OF PLANAR CUBIC BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on line graphs of planar cubic bipartite graphs belongs to NP](feedback-vertex-set-line-graph-planar-cu-2-2.md), and [SAT reduces to FEEDBACK VERTEX SET on line graphs of planar cubic bipartite graphs](sat-dec-poly-many-one-red-feedback-verte-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON LINE GRAPHS OF PLANAR CUBIC BIPARTITE GRAPHS as a decision problem](feedback-vertex-set-line-graph-planar-cu.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on line graphs of planar cubic bipartite graphs belongs to NP](feedback-vertex-set-line-graph-planar-cu-2-2.md)
- [SAT reduces to FEEDBACK VERTEX SET on line graphs of planar cubic bipartite graphs](sat-dec-poly-many-one-red-feedback-verte-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET, the problem restricted here.
- A. Munaro, "On line graphs of subcubic triangle-free graphs", Discrete Mathematics 340(6) (2017), 1210-1226, doi:10.1016/j.disc.2017.01.006, Theorem 24.
