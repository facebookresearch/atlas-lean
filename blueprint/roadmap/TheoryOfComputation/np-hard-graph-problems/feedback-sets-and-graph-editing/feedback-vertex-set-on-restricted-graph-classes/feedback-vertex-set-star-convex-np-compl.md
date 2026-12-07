# FEEDBACK VERTEX SET ON STAR CONVEX BIPARTITE GRAPHS is NP-complete

The decision problem FEEDBACK VERTEX SET ON STAR CONVEX BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET on star convex bipartite graphs belongs to NP](feedback-vertex-set-star-convex-mem-np.md), and [SAT reduces to FEEDBACK VERTEX SET on star convex bipartite graphs](sat-dec-poly-many-one-red-feedback-verte-12.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET ON STAR CONVEX BIPARTITE GRAPHS as a decision problem](feedback-vertex-set-star-convex-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET on star convex bipartite graphs belongs to NP](feedback-vertex-set-star-convex-mem-np.md)
- [SAT reduces to FEEDBACK VERTEX SET on star convex bipartite graphs](sat-dec-poly-many-one-red-feedback-verte-12.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- W. Jiang, T. Liu, T. Ren and K. Xu, "Two hardness results on feedback vertex sets", Frontiers in Algorithmics and Algorithmic Aspects in Information and Management (FAW-AAIM 2011), Lecture Notes in Computer Science 6681 (2011), 233-243, doi:10.1007/978-3-642-21204-8_26.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET (undirected version in the comment).
- ISGCI (https://www.graphclasses.org/classes/gc_1151.html), problem "Feedback vertex set" on star convex graphs: NP-complete, with the attribution to Jiang, Liu, Ren and Xu.
