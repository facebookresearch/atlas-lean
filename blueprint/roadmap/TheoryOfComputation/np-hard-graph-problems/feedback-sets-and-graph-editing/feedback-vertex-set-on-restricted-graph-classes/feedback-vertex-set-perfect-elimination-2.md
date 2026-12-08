# FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS is NP-complete

The decision problem FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP](feedback-vertex-set-perfect-elimination-2-2.md), and [SAT reduces to FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS](sat-dec-poly-many-one-red-feedback-verte-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS as a decision problem](feedback-vertex-set-perfect-elimination.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP](feedback-vertex-set-perfect-elimination-2-2.md)
- [SAT reduces to FEEDBACK VERTEX SET IN PERFECT ELIMINATION BIPARTITE GRAPHS](sat-dec-poly-many-one-red-feedback-verte-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET.
- T. Liu, "Restricted bipartite graphs: comparison and hardness results", Algorithmic Aspects in Information and Management (AAIM 2014), Lecture Notes in Computer Science 8546 (2014), 241-252, doi:10.1007/978-3-319-07956-1_22.
- M. C. Golumbic and C. F. Goss, "Perfect elimination and chordal bipartite graphs", Journal of Graph Theory 2 (1978), 155-163, doi:10.1002/jgt.3190020209 (the graph class).
- ISGCI (Information System on Graph Classes and their Inclusions), class perfect elimination bipartite (gc_122), problem Feedback vertex set: NP-complete [Liu 2014].
