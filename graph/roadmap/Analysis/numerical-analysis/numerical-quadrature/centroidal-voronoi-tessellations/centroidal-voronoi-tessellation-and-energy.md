# Centroidal Voronoi tessellation and quantization energy

Given a bounded domain $\Omega \subset \mathbb{R}^d$ with positive density $\rho \in L^1(\Omega)$, a Centroidal Voronoi Tessellation (CVT) is a Voronoi partition whose generators $z_1, \dots, z_k$ coincide with the $\rho$-weighted mass centroids of their respective Voronoi cells, associated with the quadratic quantization energy $\mathcal{F}$.

Let $d \ge 1$, let $k \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open (or compact Jordan-measurable) set of positive Lebesgue measure, and let $\rho : \Omega \to (0, \infty)$ be a measurable density satisfying $0 < \int_\Omega \rho(y)\,dy < \infty$.

**(1) Voronoi tessellation.** Given distinct generators $Z = (z_1, \dots, z_k) \in \Omega^k$, the open Voronoi cell of $z_i$ in $\Omega$ is

$$
V_i(Z) = \bigl\{ y \in \Omega : |y - z_i| < |y - z_j| \text{ for all } j \neq i \bigr\},
$$

and the closures $\overline{V_i(Z)}$ cover $\overline{\Omega}$ with pairwise intersections of Lebesgue measure zero (since each bisector hyperplane has measure zero).

**(2) Mass centroid and CVT.** For each measurable region $W \subseteq \Omega$ with positive $\rho$-mass $m(W) = \int_W \rho(y)\,dy > 0$, its $\rho$-weighted centroid is

$$
c(W) = \frac{\int_W y\,\rho(y)\,dy}{\int_W \rho(y)\,dy}.
$$

The tessellation $\{(z_i, V_i(Z))\}_{i=1}^k$ is a **Centroidal Voronoi Tessellation (CVT)** if every cell has positive mass and $z_i = c(V_i(Z))$ for every $i = 1, \dots, k$.

**(3) Quantization (CVT) energy functional.** For any generators $Z = (z_1, \dots, z_k) \in (\mathbb{R}^d)^k$ and any measurable partition $\mathcal{W} = (W_1, \dots, W_k)$ of $\Omega$, define

$$
\mathcal{K}(Z, \mathcal{W}) = \sum_{i=1}^{k} \int_{W_i} \rho(y) |y - z_i|^2 \,dy, \qquad \mathcal{F}(Z) = \int_\Omega \rho(y) \min_{1 \le i \le k} |y - z_i|^2 \,dy.
$$

For every pairwise distinct configuration $Z \in \Omega^k$, $\mathcal{F}(Z) = \mathcal{K}(Z, V(Z))$ (since bisector boundaries have measure zero).

## Depends on

- [Voronoi diagram](../../../../ComputerScience/computational-geometry/voronoi-diagrams/voronoi-diagram.md)
- [Convexity of Voronoi cells](../../../../ComputerScience/computational-geometry/voronoi-diagrams/convex-voronoi-diagram.md)

## Proof depends on

None.

## Sources

- [Q. Du, V. Faber and M. Gunzburger, *Centroidal Voronoi Tessellations: Applications and Algorithms*, SIAM Review 41(4) (1999), 637–676](https://doi.org/10.1137/s0036144599352836), Section 2.
- [S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*, Lecture Notes in Mathematics 1730, Springer, 2000](https://doi.org/10.1007/bfb0103945), Chapter I, Section 4.
