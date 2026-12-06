# Resolution length for perfect matching on random unbalanced bipartite graphs

Let $m=m(n)>n$ be an integer sequence with $\log m=o((\log n)^2)$ as $n\to\infty$. Sample a bipartite graph $G$ with $m$ left vertices and $n$ right vertices: each left vertex chooses, independently of the others, a uniformly random subset of $\lceil 8(\log m)^2\rceil$ right vertices. The degree uses binary logarithms and is rounded up to an integer.

The perfect matching CNF $\mathrm{PM}(G)$ has one Boolean variable per edge. At **every** vertex on either side it has a clause requiring at least one selected incident edge and, for each pair of distinct incident edges, a clause forbidding their simultaneous selection. It thus requires that every right vertex be covered as well as every left vertex.

With probability tending to one over $G$, every resolution refutation of $\mathrm{PM}(G)$ has length at least $\exp(\Omega(n^{1-o(1)}))$, where length is the number of clause lines. In particular, for any fixed $\eta>0$, refutations of length less than $\exp(n^{1-\eta})$ occur with probability tending to zero. The degree $8(\log m)^2$ is the specialization in the formal corollary, not the degree in the paper's informal overview.

## Depends on

- [Resolution refutation](../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)

## Proof depends on

None.

## Sources

- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020, [doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 26, §5.1, pp. 28:20–21; clauses (1a)–(1d), p. 28:2; §2 for the sampling law and length.
