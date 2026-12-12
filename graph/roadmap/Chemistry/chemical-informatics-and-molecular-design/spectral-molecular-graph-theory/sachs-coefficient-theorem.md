# Sachs' coefficient theorem for molecular characteristic polynomials

Each coefficient of the characteristic polynomial of a graph is a signed, weighted count of its Sachs subgraphs, the subgraphs all of whose components are single edges or cycles.

Let $G$ be a finite simple graph with $n\ge1$ vertices, adjacency matrix $A$, and characteristic polynomial

$$\phi(G,x)=\det(xI-A)=\sum_{k=0}^{n}a_kx^{n-k}.$$

A Sachs subgraph on $k$ vertices is a subgraph $S$ of $G$ with exactly $k$ vertices each of whose connected components is either a single edge $K_2$ or a cycle $C_\ell$ with $\ell\ge3$; let $\mathcal S_k$ be the set of these, with $\mathcal S_0=\{\varnothing\}$. Writing $c(S)$ for the number of components and $r(S)$ for the number of cycle components,

$$a_k=\sum_{S\in\mathcal S_k}(-1)^{c(S)}\,2^{r(S)}\qquad(0\le k\le n).$$

In particular $a_0=1$, $a_1=0$, $a_2=-|E|$, $a_3=-2t$ where $t$ is the number of triangles, and if $G$ is a forest then $a_{2j+1}=0$ and $a_{2j}=(-1)^jm(G,j)$, where $m(G,j)$ is the number of $j$-matchings; for forests $\phi(G,x)$ equals the matching polynomial.

## Context

Graduate spectral graph theory and Hückel theory. The theorem turns the secular determinant of a conjugated hydrocarbon into a structural count, underlying the topological theory of $\pi$-electron energy, aromaticity counts and nullity results.

## Depends on

- [The matching polynomial of a graph](../../../GraphTheory/algebraic-graph-theory/interlacing-families-and-ramanujan-lifts/matching-polynomial-of-a-graph.md)

## Proof depends on

- [The matching polynomial of a graph](../../../GraphTheory/algebraic-graph-theory/interlacing-families-and-ramanujan-lifts/matching-polynomial-of-a-graph.md)

## Expansion

By the principal-minor expansion, $a_k=(-1)^k\sum_{|U|=k}\det A[U]$. Expand $\det A[U]=\sum_\sigma\operatorname{sgn}\sigma\prod_{i\in U}A_{i\sigma(i)}$ over permutations of $U$; a term is nonzero iff each cycle of $\sigma$ is a $2$-cycle on an edge or a cyclic orientation of a cycle of $G$ of length at least $3$, i.e. iff the cycles of $\sigma$ trace a Sachs subgraph on $U$. Each such subgraph arises from exactly $2^{r(S)}$ permutations (two orientations per cycle component), all with $\operatorname{sgn}\sigma=(-1)^{k-c(S)}$, so $(-1)^k\operatorname{sgn}\sigma=(-1)^{c(S)}$. A forest has no cycles, so its Sachs subgraphs are matchings, which yields the special cases. Lean ingredients: the coefficient–principal-minor identity, the cycle decomposition of permutations with its sign formula, and a bijection between supported permutations and oriented Sachs subgraphs.

## Sources

- Horst Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem charakteristischen Polynom*, Publicationes Mathematicae Debrecen 11(1–4) (1964) 119–134. <https://doi.org/10.5486/pmd.1964.11.1-4.15>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
