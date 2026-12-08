# INTERVAL GRAPH COMPLETION ON LINE GRAPHS is NP-complete

The decision problem INTERVAL GRAPH COMPLETION ON LINE GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTERVAL GRAPH COMPLETION for edge graphs belongs to NP](interval-graph-completion-line-graphs-me.md), and [SAT reduces to INTERVAL GRAPH COMPLETION for edge graphs](sat-dec-poly-many-one-red-interval-graph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTERVAL GRAPH COMPLETION ON LINE GRAPHS as a decision problem](interval-graph-completion-line-graphs-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTERVAL GRAPH COMPLETION for edge graphs belongs to NP](interval-graph-completion-line-graphs-me.md)
- [SAT reduces to INTERVAL GRAPH COMPLETION for edge graphs](sat-dec-poly-many-one-red-interval-graph.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT35] INTERVAL GRAPH COMPLETION, p. 198, comment: "Remains NP-complete when G is restricted to be an edge graph" (the entry is credited there to Garey, Gavril, and Johnson, 1977, unpublished).
