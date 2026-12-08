# FEEDBACK VERTEX SET ON BIPARTITE PLANAR GRAPHS OF MAXIMUM DEGREE 4 is NP-complete

The decision problem FEEDBACK VERTEX SET ON BIPARTITE PLANAR GRAPHS OF MAXIMUM DEGREE 4 belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4 belongs to NP](feedback-vertex-set-bipartite-planar-max-2-2.md), and [SAT reduces to FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4](sat-dec-poly-many-one-red-feedback-verte.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON BIPARTITE PLANAR GRAPHS OF MAXIMUM DEGREE 4 as a decision problem](feedback-vertex-set-bipartite-planar-max.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4 belongs to NP](feedback-vertex-set-bipartite-planar-max-2-2.md)
- [SAT reduces to FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4](sat-dec-poly-many-one-red-feedback-verte.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET (the parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_1153` (bipartite ∩ maximum degree 4 ∩ planar), problem Feedback vertex set: NP-complete (reference note 1593, V. B. Le: "Feedback vertex set is NP-complete for planar graph of maximum degree 4. By subdividing each edge by one new vertex, it easily follows that feedback vertex set is also NP-complete on bipartite planar graphs of maximum degree 4").
