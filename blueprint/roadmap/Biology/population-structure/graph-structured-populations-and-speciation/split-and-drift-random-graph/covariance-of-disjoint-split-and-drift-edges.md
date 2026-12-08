# Covariance of disjoint split-and-drift edges

This page answers how the presence of two potential edges of the split-and-drift random graph are correlated when the two pairs of vertices have no vertex in common. An example is whether $i$ can interbreed with $j$ and $k$ with $\ell$.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$. For distinct vertices $i,j$, write $i \sim j$ when $\{i,j\}$ is an edge of $G_{n,r_n}$, and let $\mathbf{1}_{i\sim j}$ be the indicator that equals $1$ if $i \sim j$ and $0$ otherwise. $\mathrm{Cov}$ denotes covariance.

**Proposition.** For distinct vertices $i,j,k,\ell$,

$$\mathrm{Cov}(\mathbf{1}_{i\sim j}, \mathbf{1}_{k\sim \ell}) = \frac{2r_n}{(1+r_n)^2(3+r_n)(3+2r_n)}.$$

## Depends on

- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Split-and-drift graph coalescent construction](split-and-drift-graph-coalescent-construction.md)
- [Edge probability in the split-and-drift graph](edge-probability-in-the-split-and-drift-graph.md)

## Expansion

The covariance comes from the times during which the two pairs share an ancestral pair.

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 3, Proposition 3.5, <https://doi.org/10.48550/arXiv.1706.01015>.
