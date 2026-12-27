# Divergence moments of tangential edge bubble functions

The product of two neighbouring hat functions times the edge vector has divergence moments against the hat functions that vanish except at the two endpoints of the edge, where they are opposite and proportional to the volume of the edge patch.

Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a bounded open polytope and let $\mathcal{T}$ be a conforming partition of $\overline{\Omega}$ into closed $d$-simplices. Write $\mathcal{N}$ for the set of vertices (nodes) of $\mathcal{T}$, $\mathcal{E}$ for its set of edges, and $\varphi_i$ ($i \in \mathcal{N}$) for the continuous piecewise affine hat function with $\varphi_i(i) = 1$ and $\varphi_i(k) = 0$ at every other node $k$. For an edge $[i, j] \in \mathcal{E}$ let $\omega_{i,j}$ be the union of the simplices of $\mathcal{T}$ that contain $[i, j]$, and $|\omega_{i,j}|$ its volume. Then for every edge $[i, j] \in \mathcal{E}$ and every node $k \in \mathcal{N}$ the continuous piecewise quadratic vector field $\varphi_i \varphi_j (j - i)$, where $j - i \in \mathbb{R}^d$ is the edge vector, satisfies

$$
\int_\Omega \operatorname{div}\bigl(\varphi_i \varphi_j (j - i)\bigr)\, \varphi_k \,dx =
\begin{cases}
0 & \text{if } k \notin \{i, j\}, \\
|\omega_{i,j}| \, \dfrac{d!}{(d+2)!} & \text{if } k = i, \\
-|\omega_{i,j}| \, \dfrac{d!}{(d+2)!} & \text{if } k = j.
\end{cases}
$$

Equivalently, the normalized field $b_{i,j} = \frac{(d+2)!}{d!\,|\omega_{i,j}|} \varphi_i \varphi_j (j - i)$ satisfies $\int_\Omega \operatorname{div}(b_{i,j})\, \varphi_k \,dx = \delta_{i,k} - \delta_{j,k}$ for every node $k$. The identity holds for every edge, including edges contained in $\partial\Omega$, on which $\varphi_i \varphi_j (j - i)$ does not vanish.

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)

## Proof depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md)

## Sources

- [L. Diening, J. Storn, and T. Tscherpel, Fortin operator for the Taylor–Hood element, *Numer. Math.* 150 (2022), 671–689](https://doi.org/10.1007/s00211-021-01260-1), Section 2.2, Lemma 2.2 and equations (3)–(4), pp. 674–675.
