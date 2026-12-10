# The worst-case number of plane classes in a complete geometric graph

**Question as posed (TOPP 75).** For $n\ge 2$, what is the maximum, over all $n$-point sets $P$ in general position, of the minimum number of colors needed to color their complete geometric graph so that properly crossing segments have different colors? Equivalently, what is $\max_{|P|=n}\chi(X(P))$ for the proper-crossing conflict graph $X(P)$?

The drawing on $P$ is fixed before choosing the colors. In geometric thickness of an abstract graph one may instead choose the straight-line drawing to minimize the number of classes. Nor is it required here that a class be connected, acyclic, or spanning. In particular, [a counterexample to plane spanning tree partitions](../../part-04/partitioning-complete-geometric-graphs-into-plan/plane-spanning-tree-partition-refuted.md) does not by itself give the same lower bound for partitions into unrestricted plane subgraphs.

The [convex-position construction](convex-crossing-family-lower-bound.md) forces at least $\lfloor n/2\rfloor$ colors. There is a [sublinear saving from $n$ for arbitrary point sets](sublinear-plane-edge-partition-proof/sublinear-saving-for-plane-edge-partitions.md), and a [fixed-proportion saving for dense point sets](plane-partitions-for-dense-point-sets/dense-plane-partition-theorem.md). The related question whether a single absolute constant $c<1$ bounds the number of plane subgraphs by $cn$ for all point sets is Problem 16 of Bose, Hurtado, Rivera-Campo and Wood (Computational Geometry, 2006, §4) and Problem 1 of Dumitrescu and Pach (GD 2024), who answer it only for dense point sets (Theorem 2). Status: The Open Problems Project lists problem 75 as open (entry revised 1 April 2010), with the lower bound $n/2$, the upper bound $n-\sqrt{n/12}$ of Bose et al., and the conjecture that $(1-\epsilon)n$ is an upper bound for some $\epsilon>0$.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](proper-crossing-conflict-graph.md).

## Proof depends on

The worst-case question does not assume an answer.

## Expansion

When adding a bound for the worst case, keep the maximum over point sets outside the minimization over colorings. State the hypotheses on the point sets separately from any restrictions on the color classes. Bounds for a chosen drawing or for a restricted family of point sets do not settle the same optimization.

## Sources

- [The Open Problems Project, problem 75](https://topp.openproblem.net/p75) (entry revised 1 April 2010), the fixed-drawing question, its status and the bounds.
- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125; [author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), §4, Corollary 15, Problem 16 and the distinction from geometric thickness.
- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, Problem 1 and Theorem 2, p. 9:2.
