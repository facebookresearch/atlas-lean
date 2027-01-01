# Clique number bound for split-and-drift graph

This page answers how large a group of populations that can all interbreed with each other can be in the split-and-drift random graph. It concerns the clique number when the parameter grows, but more slowly than the number of vertices.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$. The clique number $\kappa_n$ of $G_{n,r_n}$ is the largest number of vertices in a complete subgraph of $G_{n,r_n}$. An event holds a.a.s. (asymptotically almost surely) when its probability tends to $1$ as $n \to \infty$. Here $\log$ is the natural logarithm, and $r_n = o(n)$ means $r_n/n \to 0$.

**Proposition.** Let $\kappa_n$ be the clique number of $G_{n,r_n}$. Then the clique number satisfies $\kappa_n \le \log(r_n)\,n/r_n$ a.a.s. when $r_n \to \infty$ with $r_n = o(n)$.

## Depends on

- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Expected clique counts of split-and-drift graph](expected-clique-counts-of-split-and-drift-graph.md)

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 1.2 (model), Section 1.3 ($r_n$), Section 3, Corollary 3.8, <https://doi.org/10.48550/arXiv.1706.01015>.
