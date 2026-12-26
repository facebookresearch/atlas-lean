# Collins–Kimball rate constant without an interaction potential

Let $D > 0$, $k_B T > 0$, $R > 0$, $k_r > 0$, and $c_\infty > 0$, with zero interaction potential ($U = 0$, $U' = 0$). There exists a [steady radial profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md) $c$ on $[R, \infty)$ with constant current $J = 4\pi r^2 D\, c'(r)$, bulk condition $c(r) \to c_\infty$ as $r \to \infty$, and the [Collins–Kimball radiation boundary condition](collins-kimball-radiation-boundary-condition.md) $J = k_r\, c(R)$ at $r = R$; every such profile is uniquely determined on $[R, \infty)$ by

$$c(r) = c_\infty \left(1 - \frac{k_r}{k_r + 4\pi D R}\frac{R}{r}\right) \qquad (r \ge R),$$

with $c(r) > 0$ on $[R, \infty)$, and the bimolecular rate constant $k = J / c_\infty$ is

$$k = \frac{4\pi D R\, k_r}{k_r + 4\pi D R} = \frac{k_S\, k_r}{k_r + k_S},$$

where $k_S = 4\pi D R$. In terms of the surface reaction velocity $\kappa > 0$ defined by $k_r = 4\pi R^2 \kappa$, $k = \frac{4\pi D R\, \kappa}{\kappa + D/R}$.

## Remarks

- Equivalently, $k^{-1} = k_S^{-1} + k_r^{-1}$. As $k_r \to \infty$, $k \to 4\pi D R$, recovering [Smoluchowski's steady radial current](../../../Biology/biophysics/diffusion-limited-rate/current-eq-smoluchowski.md).
- This also follows by specializing [the steady radial current with nonzero contact concentration](steady-radial-current-with-contact-concentration.md) to $U = 0$, where $1/\beta = \int_R^\infty r^{-2}\, dr = 1/R$.

## Context

Undergraduate or beginning graduate physical chemistry and chemical kinetics.

## Depends on

- [Is Steady Profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md)
- [Collins–Kimball radiation boundary condition](collins-kimball-radiation-boundary-condition.md)

## Proof depends on

None.

## Sources

- M. J. Del Razo and H. Qian, *A discrete stochastic formulation for reversible bimolecular reactions via diffusion encounter*, [arXiv:1511.08798v2](https://arxiv.org/pdf/1511.08798v2), Section 1.1, Eqs. (1.6)–(1.8), p. 5 (where $\sigma = R$, $c_0 = c_\infty$, and $\kappa = k_r$); published version in *Commun. Math. Sci.* 14(6) (2016), 1741–1772, [doi:10.4310/CMS.2016.v14.n6.a13](https://doi.org/10.4310/CMS.2016.v14.n6.a13) (not read; unverified).
- F. Piazza, *The physics of boundary conditions in reaction–diffusion problems*, [arXiv:2204.10410v2](https://arxiv.org/pdf/2204.10410v2), Section I, Eqs. (3)–(4), p. 1 (where $k^* = k_r$ and $h = k^*/k_S$); published version in *J. Chem. Phys.* (2022), [doi:10.1063/5.0128276](https://doi.org/10.1063/5.0128276) (not read; unverified).
- D. S. Grebenkov, *Diffusion-controlled reactions: an overview*, [arXiv:2310.01002v2](https://arxiv.org/pdf/2310.01002v2), Section III, Eq. (8) and p. 4 (giving $J(\infty) = 4\pi R D [A]_0 / (1 + D/(\kappa R))$); published version in *Molecules* 28 (2023), 7570 (not read; unverified).
- F. C. Collins and G. E. Kimball, *Diffusion-controlled reaction rates*, *J. Colloid Sci.* 4 (1949), 425–437 (not read; unverified).
