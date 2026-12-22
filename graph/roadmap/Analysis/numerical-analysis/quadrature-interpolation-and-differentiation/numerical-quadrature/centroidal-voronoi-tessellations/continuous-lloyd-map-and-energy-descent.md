# Continuous Lloyd map and strict energy descent

On a bounded convex domain $\Omega \subset \mathbb{R}^d$ with positive integrable density $\rho$, the continuous Lloyd map $T(Z) = (c(V_1(Z)), \dots, c(V_k(Z)))$ maps distinct generators into distinct interior points and strictly decreases the quantization energy $\mathcal{F}$ unless $Z$ is already a CVT.

Let $d \ge 1$, let $k \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded convex open domain, and let $\rho \in L^1(\Omega)$ satisfy $\rho(y) > 0$ a.e. on $\Omega$. For any configuration $Z = (z_1, \dots, z_k) \in \mathcal{U}_k$ of pairwise distinct points in $\Omega$, define the **continuous Lloyd map** $T : \mathcal{U}_k \to \Omega^k$ by

$$
T(Z) = \bigl(c(V_1(Z)), \dots, c(V_k(Z))\bigr), \qquad c(V_i(Z)) = \frac{\int_{V_i(Z)} y\,\rho(y)\,dy}{\int_{V_i(Z)} \rho(y)\,dy}.
$$

(This generalizes the discrete finite-sample [Lloyd step](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/cost-lloyd-le.md) to continuous densities.)

**(1) Well-definedness and distinctness.** Every Voronoi cell $V_i(Z)$ is open, convex, and nonempty; therefore $c(V_i(Z)) \in V_i(Z) \subset \Omega$ for every $i$, and the updated generators $T(Z)$ are pairwise distinct ($T(\mathcal{U}_k) \subseteq \mathcal{U}_k$).

**(2) Exact parallel-axis energy decrease.** Writing $Z' = T(Z)$ and $m_i = \int_{V_i(Z)} \rho(y)\,dy > 0$, the alternating minimization over generators (for fixed cells) and Voronoi cells (for fixed generators) yields

$$
\mathcal{F}(Z) - \mathcal{F}\bigl(T(Z)\bigr) = \sum_{i=1}^{k} m_i \bigl|z_i - z'_i\bigr|^2 + \Bigl(\mathcal{K}\bigl(Z', V(Z)\bigr) - \mathcal{K}\bigl(Z', V(Z')\bigr)\Bigr) \ge \sum_{i=1}^{k} m_i \bigl|z_i - z'_i\bigr|^2 \ge 0.
$$

**(3) Strict descent characterization.** $\mathcal{F}(T(Z)) \le \mathcal{F}(Z)$ for every $Z \in \mathcal{U}_k$, with equality $\mathcal{F}(T(Z)) = \mathcal{F}(Z)$ if and only if $T(Z) = Z$, that is, if and only if $Z$ is a Centroidal Voronoi Tessellation.

## Depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)
- [Critical-point characterization of centroidal Voronoi tessellations](cvt-critical-point-characterization.md)

## Proof depends on

- [Centroidal Voronoi tessellation and quantization energy](centroidal-voronoi-tessellation-and-energy.md)
- [Critical-point characterization of centroidal Voronoi tessellations](cvt-critical-point-characterization.md)

## Sources

- [Q. Du, M. Emelianenko and L. Ju, *Convergence of the Lloyd Algorithm for Computing Centroidal Voronoi Tessellations*, SIAM J. Numer. Anal. 44(1) (2006), 102–119](https://doi.org/10.1137/040617364), Section 2.
- [Q. Du, V. Faber and M. Gunzburger, *Centroidal Voronoi Tessellations: Applications and Algorithms*, SIAM Review 41(4) (1999), 637–676](https://doi.org/10.1137/s0036144599352836), Section 6.2.
