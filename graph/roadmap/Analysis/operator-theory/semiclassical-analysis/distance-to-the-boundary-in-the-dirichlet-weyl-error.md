# Distance to the boundary in the Dirichlet Weyl remainder

Let $\Omega\subset\mathbb R^d$, $d\ge2$, be a bounded domain with boundary $\Sigma$ of Lebesgue measure zero. Let $N_D(\lambda)$ count the Dirichlet eigenvalues of $-\Delta$ strictly below $\lambda$, with multiplicity. Write $\gamma(x)=\operatorname{dist}(x,\Sigma)$, and let $\Sigma_h=\{x\in\mathbb R^d:\gamma(x)\le h\}$ denote the two-sided boundary layer. Put $a_d=\omega_d/(2\pi)^d$, where $\omega_d$ is the volume of the unit ball.

Using cubes with side length comparable to their distance from the boundary down to scale $\lambda^{-1/2}$ gives the following estimate. For positive constants $c,C$ independent of sufficiently large $\lambda$,

$$\left|N_D(\lambda)-a_d|\Omega|\lambda^{d/2}\right|\le C\lambda^{(d-1)/2}\!\int_{\{x\in\Omega:\gamma(x)\ge c\lambda^{-1/2}\}}\frac{dx}{\gamma(x)}+C\lambda^{d/2}|\Sigma_{c\lambda^{-1/2}}|.$$

Only the first term integrates over the interior away from the boundary. The second pays for cubes at the smallest scale that meet the boundary.

## Depends on

- [Eigenvalue counting function](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md): the count uses a strict spectral threshold.
- [Dirichlet spectrum of an open set](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md): use the spectrum with a zero Dirichlet trace on the full boundary.
- [Semiclassical counting coefficient](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/semiclassical-counting-coefficient.md): the leading coefficient includes the volume of the domain.
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md): the distance is measured to the whole boundary, not to the center of the nearest cube.

## Proof depends on

- [Variational eigenvalue](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/variational-eigenvalue.md): imposing internal Dirichlet faces and, in the opposite direction, allowing independent Neumann faces gives lower and upper counts. A cube of side $s$ contributes an error on the order of $\lambda^{(d-1)/2}s^{d-1}$ when $s\sqrt{\lambda}$ is bounded below. For interior cubes replace $s^{-1}$ in $s^{d-1}=s^d/s$ by a constant times $\gamma^{-1}$. The remaining cubes have side comparable to $\lambda^{-1/2}$ and their total volume is bounded by the boundary-layer volume.

## Expansion

Attach the truncated boundary-distance cube covering and the uniform scaled cube-count remainder needed to sum the Dirichlet–Neumann bracket in §13.2.3 and Remark 13.2.5(a), pp. 367–369.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=379), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.4, Remark 13.2.5(a), p. 369, (13.2.12). The cubical upper and lower comparisons with the domain volume and the convention for the two-sided layer are in §13.2.3, pp. 367–368, (13.2.9)–(13.2.10); the box counting estimate is Theorem 13.2.4, §13.2.2. Constants absorb fixed multiples in the layer thickness.
