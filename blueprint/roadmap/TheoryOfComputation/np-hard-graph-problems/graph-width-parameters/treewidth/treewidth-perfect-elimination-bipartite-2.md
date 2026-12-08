# TREEWIDTH ON PERFECT ELIMINATION BIPARTITE GRAPHS is NP-complete

The decision problem TREEWIDTH ON PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP](treewidth-perfect-elimination-bipartite-2-2.md), and [SAT reduces to TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS](sat-dec-poly-many-one-red-treewidth-perf.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TREEWIDTH ON PERFECT ELIMINATION BIPARTITE GRAPHS as a decision problem](treewidth-perfect-elimination-bipartite.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS belongs to NP](treewidth-perfect-elimination-bipartite-2-2.md)
- [SAT reduces to TREEWIDTH OF PERFECT ELIMINATION BIPARTITE GRAPHS](sat-dec-poly-many-one-red-treewidth-perf.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Liu, "Restricted bipartite graphs: comparison and hardness results", in Algorithmic Aspects in Information and Management (AAIM 2014), Lecture Notes in Computer Science 8546, Springer (2014), 241-252, doi:10.1007/978-3-319-07956-1_22 (abstract: "We also show the NP-completeness of treewidth and feedback vertex set for perfect elimination bipartite graphs.").
