# Regimes of the split-and-drift random graph

This page answers how the shape of the split-and-drift random graph depends on how its parameter grows with the number of vertices. It concerns when the graph is complete, when a vertex is linked to all others or to none, and when the graph is empty.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$. Let $D_n$ be the degree of a fixed vertex of $G_{n,r_n}$. The graph is complete when every pair of distinct vertices is an edge, and empty when it has no edge.

**Notation.** For a positive sequence $a_n$, $r_n = o(a_n)$ means $r_n/a_n \to 0$, $r_n = \omega(a_n)$ means $r_n/a_n \to \infty$, and $r_n = \Theta(a_n)$ means that $r_n/a_n$ stays bounded away from $0$ and from $\infty$. A probability that stays in $(0,1)$ is bounded away from $0$ and from $1$. The notation $1 \ll r_n \ll n$ means $r_n \to \infty$ and $r_n = o(n)$.

**Theorem.** As $n \to \infty$:

1. $\mathbb{P}(G_{n,r_n}\text{ complete}) \to 1$ if $r_n = o(1/n)$, $\to 0$ if $r_n = \omega(1/n)$, and stays in $(0,1)$ if $r_n = \Theta(1/n)$;
2. dense regime: if $r_n = o(1)$, $\mathbb{P}(D_n = n-1) \to 1$;
3. sparse regime: if $r_n = \omega(n)$, $\mathbb{P}(D_n = 0) \to 1$;
4. $\mathbb{P}(G_{n,r_n}\text{ empty}) \to 0$ if $r_n = o(n^2)$, $\to 1$ if $r_n = \omega(n^2)$, and stays in $(0,1)$ if $r_n = \Theta(n^2)$.

Between the dense and sparse regimes lies an intermediate regime $1 \ll r_n \ll n$ with degrees of order $n/r_n$.

## Depends on

- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Split-and-drift graph expected degree and edges](split-and-drift-graph-expected-degree-and-edges.md)
- [Variance of the split-and-drift degree](variance-of-the-split-and-drift-degree.md)

## Expansion

The transitions follow from first- and second-moment arguments and the exact formula $\mathbb{P}(D_n = n-1) = \Gamma(2+2r_n)\Gamma(n+1)/\Gamma(n+1+2r_n)$, where $\Gamma$ is the gamma function.

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 3, Theorem 3.10, <https://doi.org/10.48550/arXiv.1706.01015>.
