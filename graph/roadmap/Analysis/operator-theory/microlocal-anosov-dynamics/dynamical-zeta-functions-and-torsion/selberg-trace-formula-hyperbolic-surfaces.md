# Selberg trace formula on compact hyperbolic surfaces

On a compact oriented hyperbolic surface $M = \Gamma \backslash \mathbb{H}^2$ of genus $g \ge 2$ and area $4\pi(g - 1)$, the Selberg trace formula equates the spectral sum $\sum_{j=0}^\infty h(r_j)$ over eigenvalues $\mu_j = \frac{1}{4} + r_j^2$ of $-\Delta_g$ to an identity Plancherel integral plus a geometric sum over primitive oriented closed geodesics.

Let $M = \Gamma \backslash \mathbb{H}^2$ be a compact oriented hyperbolic surface of constant Gaussian curvature $K = -1$ and genus $g \ge 2$, where $\Gamma \subset \mathrm{PSL}(2, \mathbb{R})$ is a torsion-free cocompact Fuchsian group; by Gauss–Bonnet, $\operatorname{Area}(M) = 2\pi |\chi(M)| = 4\pi(g - 1)$. Let $0 = \mu_0 < \mu_1 \le \mu_2 \le \cdots$ be the eigenvalues of the nonnegative Laplace–Beltrami operator $-\Delta_g$ on $L^2(M)$, counted with multiplicity, and write $\mu_j = \frac{1}{4} + r_j^2$ with $r_j \in [0, \infty) \cup i(0, \frac{1}{2}]$. Let $\mathcal{P}$ be the set of primitive oriented closed geodesics on $M$ with lengths $\ell(\gamma) > 0$.

**Theorem (Selberg trace formula for compact hyperbolic surfaces).** Let $\delta > 0$ and let $h : \{r \in \mathbb{C} : |\operatorname{Im} r| < \frac{1}{2} + \delta\} \to \mathbb{C}$ be an even holomorphic function satisfying $|h(r)| \le C(1 + |r|)^{-2 - \delta}$ uniformly on the strip. Let

$$
\hat{h}(u) := \frac{1}{2\pi} \int_{-\infty}^{\infty} h(r)\,e^{-i r u}\,dr \qquad (u \in \mathbb{R})
$$

be its Fourier transform. Then both sides converge absolutely and satisfy

$$
\sum_{j=0}^\infty h(r_j) = \frac{\operatorname{Area}(M)}{4\pi} \int_{-\infty}^{\infty} r \tanh(\pi r)\,h(r)\,dr + \sum_{\gamma \in \mathcal{P}} \sum_{m=1}^\infty \frac{\ell(\gamma)}{2 \sinh(m\ell(\gamma)/2)}\,\hat{h}\bigl(m\ell(\gamma)\bigr).
$$

## Depends on

- [Selberg trace formula for compact quotients](../../../../RepresentationTheory/automorphic-representations/trace-formula-shimura-and-global-langlands/selberg-trace-formula-compact-quotient.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Generalized Gauss–Bonnet–Chern theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Proof depends on

- [Selberg trace formula for compact quotients](../../../../RepresentationTheory/automorphic-representations/trace-formula-shimura-and-global-langlands/selberg-trace-formula-compact-quotient.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Generalized Gauss–Bonnet–Chern theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Sources

- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Volume I*, Lecture Notes in Mathematics 548, Springer, 1976, Chapter 2, Theorem 4.1, [DOI: 10.1007/BFb0079608](https://doi.org/10.1007/BFb0079608).
- D. Fried, *Fuchsian groups and Reidemeister torsion*, Contemp. Math. 53 (1986), 141–163, §1, [DOI: 10.1090/conm/053/853556](https://doi.org/10.1090/conm/053/853556).
