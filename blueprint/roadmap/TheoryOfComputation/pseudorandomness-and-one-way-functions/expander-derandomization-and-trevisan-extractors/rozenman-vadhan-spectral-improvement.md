# Spectral-gap improvement of derandomized squaring

If $G$ is an $(N, D, \lambda)$-graph and $H$ is a $(D, d, \mu)$-graph, then the derandomized square $G \circledS H$ is an $(N, D d, 1 - (1 - \lambda^2)(1 - \mu))$-graph, improving expansion without squaring the degree.

## Statement

Let $N, D, d \ge 1$, let $G$ be an $(N, D, \lambda)$-graph with $\lambda \in [0, 1]$, and let $H$ be a $(D, d, \mu)$-graph with $\mu \in [0, 1]$. Then the derandomized square $G \circledS H$ is an $(N, D d, \gamma)$-graph with

$$
\gamma \le 1 - (1 - \lambda^2)(1 - \mu) = \lambda^2 + \mu - \lambda^2 \mu \le \lambda^2 + \mu.
$$

## Proof

Let $A_G$ and $A_H$ be the normalized random-walk matrices of $G$ and $H$, and write $J_D$ for the $D \times D$ all-$(1/D)$ matrix. Decompose $A_H = (1 - \mu) J_D + \mu E$ where $E$ is a symmetric operator of spectral norm at most $1$ on $\mathbb{R}^D$ (since $A_H$ preserves the constant vector and has spectral norm at most $\mu$ on its orthogonal complement). Lifting to the edge space $\mathbb{R}^N \otimes \mathbb{R}^D$, the normalized walk matrix of $G \circledS H$ decomposes as a convex combination $(1 - \mu) A_G^2 + \mu B$, where $B$ has spectral norm at most $1$ on vectors orthogonal to constants on $\mathbb{R}^N$. Since $A_G^2$ has norm at most $\lambda^2$ on that subspace, the triangle inequality yields norm at most $(1 - \mu)\lambda^2 + \mu = 1 - (1 - \lambda^2)(1 - \mu)$.

## Depends on

- [Rozenman–Vadhan derandomized graph squaring](rozenman-vadhan-derandomized-squaring.md)
- [$(N, D, \lambda)$-graph given by a rotation map](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph.md)

## Proof depends on

- [Rozenman–Vadhan derandomized graph squaring](rozenman-vadhan-derandomized-squaring.md)
- [$(N, D, \lambda)$-graph given by a rotation map](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph.md)
- [Squaring squares the spectral parameter](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph-square.md)

## Sources

- E. Rozenman and S. Vadhan, "Derandomized squaring of graphs", *Proceedings of APPROX–RANDOM 2005*, LNCS 3624, pp. 436–447, 2005, Theorem 3.2, [https://doi.org/10.1007/11538462_37](https://doi.org/10.1007/11538462_37).
- S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3):1–336, 2012, Section 4.3, [https://doi.org/10.1561/0400000010](https://doi.org/10.1561/0400000010).
