# Critical-point characterization of centroidal Voronoi tessellations

For a bounded domain $\Omega \subset \mathbb{R}^d$ with continuous positive density $\rho$, the quantization energy $\mathcal{F}(Z)$ is continuously differentiable on configurations of distinct generators with gradient $\nabla_{z_i} \mathcal{F}(Z) = 2 m_i(Z)(z_i - z_i^*)$, so CVTs are precisely the critical points of $\mathcal{F}$ with distinct generators.

Let $d \ge 1$, let $k \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain, and let $\rho \in C(\overline{\Omega})$ be strictly positive on $\overline{\Omega}$ (or $\rho \in L^1(\Omega)$ with $\rho > 0$ a.e.). Let $\mathcal{U}_k \subset \Omega^k$ be the open set of pairwise distinct generator configurations $Z = (z_1, \dots, z_k)$ ($z_i \neq z_j$ for all $i \neq j$).

**(1) Exact gradient of the quantization energy.** On $\mathcal{U}_k$, $\mathcal{F}$ is continuously differentiable and its partial gradient with respect to generator $z_i$ is

$$
\nabla_{z_i} \mathcal{F}(Z) = 2 \int_{V_i(Z)} \rho(y) (z_i - y)\,dy = 2 \,m_i(Z)\,\bigl(z_i - z_i^*\bigr),
$$

where $m_i(Z) = \int_{V_i(Z)} \rho(y)\,dy > 0$ and $z_i^* = c(V_i(Z))$ is the $\rho$-weighted centroid of $V_i(Z)$. Boundary-variation integrals along shared Voronoi facets $\partial V_i \cap \partial V_j$ cancel identically because $|y - z_i|^2 = |y - z_j|^2$ on every bisector.

**(2) Critical-point equivalence.** A configuration $Z \in \mathcal{U}_k$ with positive cell masses is a critical point of $\mathcal{F}$ ($\nabla \mathcal{F}(Z) = 0$) if and only if $\{(z_i, V_i(Z))\}_{i=1}^k$ is a Centroidal Voronoi Tessellation. In particular, every local or global minimizer of $\mathcal{F}$ over $\overline{\Omega}^k$ (when $\Omega$ is convex, so centroids lie in $\Omega$ and minimizers have distinct generators) is a CVT.

## Depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Proof depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)

## Sources

- [Q. Du, V. Faber and M. Gunzburger, *Centroidal Voronoi Tessellations: Applications and Algorithms*, SIAM Review 41(4) (1999), 637–676](https://doi.org/10.1137/s0036144599352836), Section 3, Proposition 3.1.
- [Q. Du, M. Emelianenko and L. Ju, *Convergence of the Lloyd Algorithm for Computing Centroidal Voronoi Tessellations*, SIAM J. Numer. Anal. 44(1) (2006), 102–119](https://doi.org/10.1137/040617364), Section 2.
