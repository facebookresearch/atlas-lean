# Edge probability in the split-and-drift graph

This page answers how likely it is that two given populations can still interbreed in the split-and-drift random graph. In other words, it gives the probability that two fixed distinct vertices are linked by an edge.

**Setting.** As a null model for speciation, the vertices $V = \{1,\dots,n\}$ are populations and edges mean that two populations can still interbreed. The graph evolves by vertex duplication (each vertex $i$ duplicates at rate $1$, choosing another vertex $j$ uniformly and replacing it by a copy of itself: $j$ loses its edges and is linked to $i$ and to all neighbors of $i$) and edge removal (each edge disappears at rate $\rho_n$). This Markov chain on graphs has a unique stationary law, and the split-and-drift random graph $G_{n,r_n}$ is a sample from it, parametrized by $r_n = \frac{n-1}{2}\rho_n$. For distinct vertices $i,j$, write $i \sim j$ when $\{i,j\}$ is an edge of $G_{n,r_n}$.

**Proposition.** For distinct vertices $i,j$,

$$\mathbb{P}(i \sim j) = \frac{1}{1+r_n}.$$

## Depends on

- [The split-and-drift random graph](the-split-and-drift-random-graph.md)

## Proof depends on

- [Split-and-drift graph coalescent construction](split-and-drift-graph-coalescent-construction.md)

## Expansion

In the coalescent representation, $\{i,j\}$ is an edge iff no edge-removal event hit the ancestral pair before the two lineages merged. Since a pair coalesces at rate $1$ and is killed at rate $r_n$ in these units, $\mathbb{P}(i \sim j) = 1/(1+r_n)$.

## Sources

- François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", *Stochastic Process. Appl.* 129(6) (2019), 2010–2048. <https://doi.org/10.1016/j.spa.2018.06.009>
- Preprint version (the locators in this item follow its numbering): François Bienvenu, Florence Débarre and Amaury Lambert, "The split-and-drift random graph, a null model for speciation", arXiv:1706.01015 (2017), Section 3, Proposition 3.1, <https://doi.org/10.48550/arXiv.1706.01015>.
