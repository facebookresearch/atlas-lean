# Incompressible porous media (IPM) and Muskat interface equations

The two-dimensional incompressible porous media equation advects fluid density via Darcy's law $u = (-R_1 R_2 \rho, R_1^2 \rho)$, while its sharp two-fluid interface reduction yields the Muskat contour-dynamics equation.

Let $x = (x_1, x_2) \in \mathbb{R}^2$, let $\nabla^\perp = (\partial_2, -\partial_1)$, and let $R_j$ denote the planar Riesz transform with Fourier symbol $-\mathrm{i}\xi_j / |\xi|$.

1. **Incompressible porous media (IPM) equation:** A density field $\rho : \mathbb{R}^2 \times I \to \mathbb{R}$ and divergence-free velocity $u : \mathbb{R}^2 \times I \to \mathbb{R}^2$ solve the **IPM equation** if they obey transport coupled to **Darcy's law** under vertical gravity $(0, -1)$:

$$
\partial_t \rho + (u \cdot \nabla) \rho = 0, \qquad u + \nabla p = (0, -\rho), \qquad \nabla \cdot u = 0,
$$

equivalently $u = -\nabla^\perp (-\Delta)^{-1} \partial_1 \rho = \nabla^\perp \Delta^{-1} \partial_1 \rho = (-R_1 R_2 \rho, R_1^2 \rho)$.

2. **Muskat interface equation:** For two immiscible incompressible fluids of constant densities $\rho_1$ (upper region $x_2 > f(x_1, t)$) and $\rho_2$ (lower region $x_2 < f(x_1, t)$) separated by a graph interface $x_2 = f(x_1, t)$, under the normalization $\mu / \kappa = g = 1$, the interface satisfies the **Muskat contour-dynamics equation** (Córdoba and Gancedo 2007, Eq. (16)):

$$
\partial_t f(x, t) = \frac{\rho_2 - \rho_1}{2\pi} \operatorname{p.v.} \int_{\mathbb{R}} \frac{(\partial_x f(x, t) - \partial_x f(x - y, t)) \, y}{y^2 + (f(x, t) - f(x - y, t))^2} \, dy.
$$

## Depends on

- [Surface quasi-geostrophic and alpha-SQG active scalar equations](surface-quasi-geostrophic-active-scalar-equation.md)

## Proof depends on

None.

## Sources

- D. Córdoba and F. Gancedo, *Contour dynamics of incompressible 3-D fluids in a porous medium with different densities*, Commun. Math. Phys. 273(2) (2007), 445–471, Sections 1–2, Eq. (16), [DOI:10.1007/s00220-007-0246-y](https://doi.org/10.1007/s00220-007-0246-y).
