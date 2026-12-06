# Resolution length for random functional pigeonhole formulas of logarithmic degree

Let $m=m(n)>n$ be an integer sequence with $\log m=o((\log n)^2)$ as $n\to\infty$, the regime denoted $m\le n^{o(\log n)}$. In the random bipartite graph $G$ with $m$ pigeons and $n$ holes, each pigeon independently chooses a uniformly random subset of $\lceil\log m\rceil$ distinct holes. Logarithms in the degree are binary; the ceiling makes the degree an integer.

Give each edge a Boolean variable. The functional pigeonhole CNF $\mathrm{FPHP}(G)$ requires at least one selected edge at each pigeon and forbids selecting any two incident edges, at either a pigeon or a hole. There is no onto requirement at the holes.

Asymptotically almost surely the minimum length of a resolution refutation of $\mathrm{FPHP}(G)$ is at least $\exp(\Omega(n^{1-o(1)}))$. The probability is over $G$, not the refutation; length counts clause lines. In particular, for each fixed $\eta>0$, the probability that there is a refutation shorter than $\exp(n^{1-\eta})$ tends to zero.

## Depends on

- [Resolution refutation](../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)

## Proof depends on

None.

## Sources

- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020, [doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 16, §4.1, p. 28:14; clauses (1a)–(1c), p. 28:2; §2 for the sampling law and length.
