# Variance of the split-and-drift degree

This page answers how much the number of populations that a given population can interbreed with varies around its mean in the split-and-drift random graph. It concerns the variance of the degree of a fixed vertex.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$. Let $D_n$ be the degree of a fixed vertex of $G_{n,r_n}$, and let $\mathrm{Var}$ denote variance.

**Proposition.** With $D_n$ the degree of a vertex,

$$\mathrm{Var}(D_n) = \frac{r_n(n-1)(1+2r_n+n)}{(1+r_n)^2(3+2r_n)}.$$

## Depends on

- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Edge probability in the split-and-drift graph](edge-probability-in-the-split-and-drift-graph.md)
- [Covariance of adjacent split-and-drift edges](covariance-of-adjacent-split-and-drift-edges.md)

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 1.2 (model), Section 1.3 ($r_n$), Section 3, Corollary 3.4 (also Table 1), <https://doi.org/10.48550/arXiv.1706.01015>.
