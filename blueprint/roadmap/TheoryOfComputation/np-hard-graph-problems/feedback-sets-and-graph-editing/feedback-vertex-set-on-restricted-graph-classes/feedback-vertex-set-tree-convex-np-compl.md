# FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS is NP-complete

The decision problem FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS belongs to NP](feedback-vertex-set-tree-convex-mem-np.md), and [SAT reduces to FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS](sat-dec-poly-many-one-red-feedback-verte-13.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS as a decision problem](feedback-vertex-set-tree-convex-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS belongs to NP](feedback-vertex-set-tree-convex-mem-np.md)
- [SAT reduces to FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS](sat-dec-poly-many-one-red-feedback-verte-13.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET.
- C. Wang, T. Liu, W. Jiang and K. Xu, "Feedback vertex sets on tree convex bipartite graphs", Combinatorial Optimization and Applications (COCOA 2012), Lecture Notes in Computer Science 7402 (2012), 95-102, doi:10.1007/978-3-642-31770-5_9.
- W. Jiang, T. Liu, T. Ren and K. Xu, "Two hardness results on feedback vertex sets", Frontiers in Algorithmics and Algorithmic Aspects in Information and Management (FAW-AAIM 2011), Lecture Notes in Computer Science 6681 (2011), 233-243, doi:10.1007/978-3-642-21204-8_26.
- ISGCI (Information System on Graph Classes and their Inclusions), class tree convex (gc_1150), problem Feedback vertex set: NP-complete [Wang et al. 2012], NP-complete on star convex [Jiang et al. 2011].
