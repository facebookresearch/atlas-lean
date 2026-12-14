# Elgindi–Jeong finite-time Boussinesq blow-up in sector domains

On the symmetric planar sector domains $\Omega_\gamma = \{x_1 \ge \gamma |x_2|\}$ ($\gamma > 0$) with horizontal gravity along $-e_1$, there exist finite-energy Lipschitz continuous initial velocity and density fields, smooth away from the corner, whose unique local strong solutions to the two-dimensional inviscid Boussinesq equations blow up in finite time.

**Theorem (Elgindi–Jeong).** For any $\gamma > 0$, consider the planar sector domain

$$
\Omega_\gamma := \left\{ (x_1, x_2) \in \mathbb{R}^2 : x_1 \ge \gamma |x_2| \right\}
$$

(opening angle $2\arctan(1/\gamma) < \pi$) with impermeable boundary condition $u \cdot \mathbf{n} = 0$ on $\partial\Omega_\gamma$ and horizontal gravity pushing in the $-e_1$ direction ($\partial_t u + u \cdot \nabla u + \nabla p = (-\rho, 0)^T$, $\partial_t \rho + u \cdot \nabla \rho = 0$). There exists a Banach space $X \subset W^{1,\infty}(\Omega_\gamma)$ of Lipschitz vector/scalar fields such that:

1. **Local well-posedness:** For every $(u_0, \rho_0) \in X$, the 2D Boussinesq system has a unique local strong solution on $[0, T)$ with $T > 0$ depending on $\|(u_0, \rho_0)\|_X$, and all zero-density solutions ($\rho_0 \equiv 0$, i.e. 2D Euler) remain in $X$ globally for all $t \ge 0$.
2. **Finite-time singularity:** There exist finite-energy initial data $(u_0, \rho_0) \in X \cap L^2(\Omega_\gamma)$, which are $C^\infty$-smooth away from the origin $(0, 0)$, such that the unique local strong solution stays finite in $W^{1,\infty}(\Omega_\gamma)$ on $[0, 1)$ and blows up as $t \to 1^-$:

$$
\limsup_{t \to 1^-} \|\nabla u(t)\|_{L^\infty(\Omega_\gamma)} = \limsup_{t \to 1^-} \|\nabla \rho(t)\|_{L^\infty(\Omega_\gamma)} = +\infty.
$$

## Depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)

## Proof depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)
- [Elgindi–Jeong sector and complex-power conventions](elgindi-jeong-sector-and-complex-power-conventions.md)
- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)
- [Elgindi–Jeong Hölder product rule](elgindi-jeong-holder-product-rule.md)
- [Elgindi–Jeong sector Dirichlet Green functions](elgindi-jeong-sector-dirichlet-green-function.md)
- [Elgindi–Jeong sector Poisson existence and uniqueness](elgindi-jeong-sector-poisson-existence-uniqueness.md)

## Expansion

The scale-invariant Hölder definition, product rule, sector and complex-power conventions, Dirichlet Green functions, and Poisson existence-and-uniqueness statement underlying the first part of (1) are recorded in the prerequisite pages above. Their unresolved conventions and proof dependencies remain open.

The remaining expansion is: (1) Hölder and critical-space elliptic regularity estimates for the Dirichlet Laplacian on the sector $\Omega_\gamma$, including the connection between this symmetric sector and the source's $\Omega_\beta$ setting; (2) local well-posedness of the 2D Boussinesq system in $X \subset W^{1,\infty}(\Omega_\gamma)$ and global well-posedness of 2D Euler ($\rho \equiv 0$) in $X$; (3) reduction of scale-invariant (homogeneous degree-zero vorticity) solutions to a 1D angular PDE system on $[-\arctan(1/\gamma), \arctan(1/\gamma)]$; (4) positivity, monotonicity, and finite-time blow-up for the 1D angular system; and (5) radial cutoff localization producing finite-energy solutions that retain finite-time blow-up at the corner.

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, Abstract, Section 1.3, Remark 1.4, and Corollary 1.1, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5)).
- T. M. Elgindi, *Finite-time singularity formation for $C^{1,\alpha}$ solutions to the incompressible Euler equations on $\mathbb{R}^3$*, Ann. of Math. (2) 194(3) (2021), 647–727, Theorem 1, [DOI:10.4007/annals.2021.194.3.2](https://doi.org/10.4007/annals.2021.194.3.2).
