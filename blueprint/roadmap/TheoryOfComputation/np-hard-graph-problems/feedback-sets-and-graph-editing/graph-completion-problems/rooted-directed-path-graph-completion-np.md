# ROOTED DIRECTED PATH GRAPH COMPLETION is NP-complete

The decision problem ROOTED DIRECTED PATH GRAPH COMPLETION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ROOTED DIRECTED PATH GRAPH COMPLETION belongs to NP](rooted-directed-path-graph-completion-me.md), and [SAT reduces to ROOTED DIRECTED PATH GRAPH COMPLETION](sat-dec-poly-many-one-red-rooted-directe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ROOTED DIRECTED PATH GRAPH COMPLETION as a decision problem](rooted-directed-path-graph-completion-de.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ROOTED DIRECTED PATH GRAPH COMPLETION belongs to NP](rooted-directed-path-graph-completion-me.md)
- [SAT reduces to ROOTED DIRECTED PATH GRAPH COMPLETION](sat-dec-poly-many-one-red-rooted-directe.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT36] PATH GRAPH COMPLETION, p. 199 (comment: "Corresponding problem in which G' must be the intersection graph of a family of directed paths on an oriented tree (i.e., rooted, with all arcs directed away from the root) is also NP-complete"; reference: F. Gavril, 1977b).
