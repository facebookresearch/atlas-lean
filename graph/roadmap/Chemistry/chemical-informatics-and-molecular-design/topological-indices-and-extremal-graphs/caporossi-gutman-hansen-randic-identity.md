# Caporossi-Gutman-Hansen-Pavlovic Randic Index Identity

For every graph without isolated vertices on $n$ vertices, the Randic index equals $n/2$ minus half the sum over edges $uv$ of $(d_u^{-1/2}-d_v^{-1/2})^2$; hence it is at most $n/2$, with equality exactly when every component is regular.

Let $G=(V,E)$ be a finite simple graph with $n\ge 1$ vertices and no isolated vertices, so every degree $d_v$ is at least $1$. The Randic connectivity index is

$$
R(G)=\sum_{uv\in E}\frac{1}{\sqrt{d_ud_v}} .
$$

Then

$$
R(G)=\frac{n}{2}-\frac12\sum_{uv\in E}\left(\frac{1}{\sqrt{d_u}}-\frac{1}{\sqrt{d_v}}\right)^2 .
$$

Consequently $R(G)\le n/2$, with equality if and only if every connected component of $G$ is a regular graph.

## Context
The Randic index is the most widely used degree-based descriptor of molecular branching. This identity expresses its deficit from the maximum $n/2$ as an explicit sum of squares, so maximal Randic index characterizes graphs whose bonds join atoms of equal degree.

## Depends on
None.

## Proof depends on
None.

## Expansion
Expanding the square gives $\sum_{uv\in E}\left(1/d_u+1/d_v\right)-2R(G)$. In the first sum each vertex $v$ appears once for each of its $d_v$ incident edges with weight $1/d_v$, so the sum equals $\sum_{v\in V}d_v\cdot(1/d_v)=n$, which uses that no degree is zero. Rearranging gives the identity, and since the subtracted sum is nonnegative, $R(G)\le n/2$ with equality iff $d_u=d_v$ for every edge $uv$, which on a connected component means the degree is constant. Prerequisites include the handshake-style regrouping of a sum over edges as a sum over vertex-edge incidences, real square roots, and the propagation of equal degrees along paths in a connected component.

## Sources
- G. Caporossi, I. Gutman, P. Hansen, L. Pavlovic, Graphs with maximum connectivity index, Computational Biology and Chemistry 27 (2003) 85-90. [doi:10.1016/S0097-8485(02)00016-5](https://doi.org/10.1016/S0097-8485%2802%2900016-5)
