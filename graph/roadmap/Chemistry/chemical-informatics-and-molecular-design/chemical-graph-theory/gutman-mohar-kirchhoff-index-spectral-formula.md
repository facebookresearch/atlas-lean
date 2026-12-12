# Gutman–Mohar Kirchhoff index spectral theorem

For a connected graph on $n$ vertices, the Kirchhoff index (the sum of effective resistances over all vertex pairs, unit resistors on edges) equals $n$ times the sum of the reciprocals of the nonzero Laplacian eigenvalues.

Let $G=(V,E)$ be a finite connected simple graph with $n\ge1$ vertices, Laplacian $L=D-A$ (degree matrix minus adjacency matrix) and Laplacian eigenvalues $0=\mu_1\le\mu_2\le\dots\le\mu_n$; for $n\ge2$ connectedness is exactly the condition $\mu_2>0$, so every $\mu_i$ with $i\ge2$ is positive. Place a unit resistor on every edge and let $r(x,y)$ be the effective resistance between $x$ and $y$, i.e. $r(x,y)=(e_x-e_y)^{\mathsf T}L^{+}(e_x-e_y)$ with $L^{+}$ the Moore–Penrose pseudoinverse. The Kirchhoff index is $Kf(G)=\sum_{\{x,y\}}r(x,y)$ over unordered pairs of distinct vertices. Then

$$Kf(G)=n\sum_{i=2}^{n}\frac{1}{\mu_i}.$$

For $n=1$ both sides are $0$ (empty sums). If $G$ is a tree then $r(x,y)=d(x,y)$, so $Kf(G)$ is the Wiener index.

## Context

Graduate chemical graph theory. The right-hand side was introduced as the quasi-Wiener index; Gutman and Mohar proved it coincides with Klein and Randić's resistance-distance Kirchhoff index. For disconnected graphs the effective resistance between components is infinite and the formula does not apply.

## Depends on

- [Weighted Laplacian of a multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Effective resistance](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance.md)

## Proof depends on

- [Weighted Laplacian of a multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Effective resistance](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance.md)

## Expansion

Let $u_1=n^{-1/2}\mathbf 1,u_2,\dots,u_n$ be an orthonormal eigenbasis of $L$; then $L^{+}=\sum_{i\ge2}\mu_i^{-1}u_iu_i^{\mathsf T}$, $L^{+}\mathbf 1=0$ and $\operatorname{tr}L^{+}=\sum_{i\ge2}\mu_i^{-1}$. Summing over ordered pairs, $\sum_{x,y}(e_x-e_y)^{\mathsf T}L^{+}(e_x-e_y)=2n\operatorname{tr}L^{+}-2\,\mathbf 1^{\mathsf T}L^{+}\mathbf 1=2n\operatorname{tr}L^{+}$, and dividing by $2$ for unordered pairs gives the claim. Lean ingredients: the spectral decomposition of the real symmetric Laplacian, the pseudoinverse formula for effective resistance on a connected graph, and the kernel $\ker L=\mathbb R\mathbf 1$.

## Sources

- Ivan Gutman and Bojan Mohar, *The Quasi-Wiener and the Kirchhoff Indices Coincide*, Journal of Chemical Information and Computer Sciences 36(5) (1996) 982–985. <https://doi.org/10.1021/ci960007t>
