# Collins–Kimball radiation boundary condition

Let $D > 0$ be a diffusion coefficient, $k_B T > 0$ thermal energy, $R > 0$ a contact radius, $U$ a radial interaction potential differentiable within $[R, \infty)$ at $R$ with derivative $U'(R)$, and $k_r \ge 0$ a total intrinsic reaction rate constant (equivalently $k_r = 4\pi R^2 \kappa$ for a surface reaction velocity $\kappa \ge 0$). A radial concentration profile $c$ having derivative $c'(R)$ within $[R, \infty)$ at $R$ satisfies the **Collins–Kimball radiation boundary condition** (partially absorbing or Robin boundary condition, and when $U \neq 0$ the Collins–Kimball–Debye boundary condition) at $r = R$ if

$$4\pi R^2 D\bigl(c'(R) + c(R)\, U'(R)/k_B T\bigr) = k_r\, c(R).$$

In the absence of an interaction potential ($U' = 0$), this simplifies to $4\pi R^2 D\, c'(R) = k_r\, c(R)$ (equivalently $D\, c'(R) = \kappa\, c(R)$). When $c$ is a [steady radial profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md) with constant radial current $J = 4\pi r^2 D\bigl(c'(r) + c(r)\, U'(r)/k_B T\bigr)$ for $r \ge R$, the condition becomes $J = k_r\, c(R)$.

## Remarks

- Limiting cases: $k_r = 0$ gives the reflecting (zero-flux) boundary condition $c'(R) + c(R)\, U'(R)/k_B T = 0$, whereas dividing by $k_r$ and letting $k_r \to \infty$ recovers the perfectly absorbing (Dirichlet) boundary condition $c(R) = 0$.
- Units and parameterization: $k_r$ has dimensions of volume per time, whereas $\kappa = k_r / (4\pi R^2)$ has dimensions of velocity (length per time).

## Context

Graduate physical chemistry and reaction–diffusion kinetics.

## Depends on

- [Is Steady Profile](../../../Biology/biophysics/diffusion-limited-rate/is-steady-profile.md)

## Proof depends on

None.

## Sources

- M. J. Del Razo and H. Qian, *A discrete stochastic formulation for reversible bimolecular reactions via diffusion encounter*, [arXiv:1511.08798v2](https://arxiv.org/pdf/1511.08798v2), Section 1.1, Eq. (1.6), p. 5 (for $U = 0$ with parameter $\kappa = k_r$), and Section 3.5, p. 24 (for the Collins–Kimball–Debye condition with potential $U(r)$); published version in *Commun. Math. Sci.* 14(6) (2016), 1741–1772, [doi:10.4310/CMS.2016.v14.n6.a13](https://doi.org/10.4310/CMS.2016.v14.n6.a13) (not read; unverified).
- F. Piazza, *The physics of boundary conditions in reaction–diffusion problems*, [arXiv:2204.10410v2](https://arxiv.org/pdf/2204.10410v2), Section I, Eq. (3), p. 1 (for $U = 0$ with parameter $k^* = k_r$, crediting Collins and Kimball 1949); published version in *J. Chem. Phys.* (2022), [doi:10.1063/5.0128276](https://doi.org/10.1063/5.0128276) (not read; unverified).
- D. S. Grebenkov, *Diffusion-controlled reactions: an overview*, [arXiv:2310.01002v2](https://arxiv.org/pdf/2310.01002v2), Section III, Eq. (8), pp. 3–4 (for $U = 0$ with surface reactivity $\kappa$, noting the inward normal derivative into the reactive sphere equals $-c'(R)$); published version in *Molecules* 28 (2023), 7570 (not read; unverified).
- F. C. Collins and G. E. Kimball, *Diffusion-controlled reaction rates*, *J. Colloid Sci.* 4 (1949), 425–437 (not read; unverified).
