# Expected clique counts of split-and-drift graph

This page answers how many groups of $k$ populations that can all interbreed with each other the split-and-drift random graph contains on average. It concerns the mean number of complete subgraphs on $k$ vertices.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$. For an integer $k$ with $2 \le k \le n$, a $k$-clique is a set of $k$ vertices that are all pairwise linked by edges. Let $X_{n,k}$ be the number of $k$-cliques of $G_{n,r_n}$, and let $\binom nk$ be the number of $k$-element subsets of $V$.

**Proposition.** With $X_{n,k}$ the number of $k$-cliques,

$$\mathbb{E}(X_{n,k}) = \binom nk\Big(\frac{1}{1+r_n}\Big)^{k-1}.$$

## Depends on

- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Split-and-drift graph coalescent construction](split-and-drift-graph-coalescent-construction.md)

## Expansion

A $k$-clique requires $k-1$ successive merger intervals to be free of removals, giving $(1+r_n)^{-(k-1)}$.

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 3, Proposition 3.7, <https://doi.org/10.48550/arXiv.1706.01015>.
