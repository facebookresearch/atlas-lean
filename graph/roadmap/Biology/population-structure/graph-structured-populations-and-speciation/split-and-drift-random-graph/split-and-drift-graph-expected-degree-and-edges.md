# Split-and-drift graph expected degree and edges

This page answers how many populations a given population can interbreed with on average in the split-and-drift random graph, and how many interbreeding pairs there are on average. It concerns the mean degree of a vertex and the mean number of edges.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$. Let $D_n$ be the degree of a fixed vertex of $G_{n,r_n}$ and $|E_n|$ the number of edges of $G_{n,r_n}$, and write $\binom n2 = n(n-1)/2$.

**Proposition.** With $D_n$ the degree of a vertex and $|E_n|$ the number of edges,

$$\mathbb{E}(D_n) = \frac{n-1}{1+r_n}, \qquad \mathbb{E}|E_n| = \binom n2\frac{1}{1+r_n}.$$

## Depends on

- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Edge probability in the split-and-drift graph](edge-probability-in-the-split-and-drift-graph.md)

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 1.2 (model), Section 1.3 ($r_n$), Section 3, Corollary 3.2, <https://doi.org/10.48550/arXiv.1706.01015>.
