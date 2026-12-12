# Brenner Macrotransport Theory in Spatially Periodic Porous Media

A tracer advected by a steady periodic flow and diffusing through a spatially periodic porous medium spreads, at long times, like a Gaussian with mean drift $\bar U$ and a symmetric positive definite dispersivity $\bar D^*$ computed from a single periodic cell problem.

Let $Y=[0,1)^3$ be the unit cell and $Y_f\subset Y$ its fluid part, such that the periodic extension $\Omega_f=\bigcup_{m\in\mathbb{Z}^3}(Y_f+m)$ is open, connected and has smooth boundary $\partial\Omega_f$ on the solid. Let $u:\overline{\Omega_f}\to\mathbb{R}^3$ be a smooth, $\mathbb{Z}^3$-periodic velocity field with $\nabla\cdot u=0$ in $\Omega_f$ and $u\cdot n=0$ on $\partial\Omega_f$, and let $D>0$ be the molecular diffusivity. Write $\langle f\rangle=|Y_f|^{-1}\int_{Y_f}f$ and $\bar U=\langle u\rangle$. A tracer density $c(x,t)$ evolves by $\partial_tc+u\cdot\nabla c=D\nabla^2c$ in $\Omega_f$ with no-flux condition $n\cdot(D\nabla c-uc)=0$ on $\partial\Omega_f$, from a nonnegative initial density of unit mass and finite second moment. Let $\chi=(\chi_1,\chi_2,\chi_3)$ be the periodic, zero-mean solution of the cell problem

$$
u\cdot\nabla\chi_j-D\nabla^2\chi_j=\bar U_j-u_j\ \text{in } Y_f,\qquad n\cdot(\nabla\chi_j+e_j)=0\ \text{on }\partial\Omega_f,
$$

and define

$$
\bar D^*=D\,\big\langle(I+\nabla\chi)^{\mathsf T}(I+\nabla\chi)\big\rangle .
$$

Then, for the tracer position $X_t$ with law $c(\cdot,t)$, as $t\to\infty$

$$
\mathbb{E}[X_t]=\bar Ut+O(1),\qquad \mathbb{E}\big[(X_t-\bar Ut)(X_t-\bar Ut)^{\mathsf T}\big]=2\bar D^*t+o(t),
$$

and $\bar D^*$ is symmetric positive definite with $\bar D^*\ge D\,(I+\langle\nabla\chi\rangle)^{\mathsf T}(I+\langle\nabla\chi\rangle)$ in the sense of quadratic forms. For Poiseuille flow of mean speed $\bar U$ in a straight circular tube of radius $a$ (treated as periodic along the axis only), the axial component reduces to the Taylor–Aris value $D(1+\bar U^2a^2/(48D^2))$.

## Context

Macrotransport theory is the rigorous basis for hydrodynamic dispersion coefficients used in chromatography, packed-bed reactors and groundwater transport, and generalizes Taylor–Aris dispersion from tubes to arbitrary periodic pore geometries.

## Depends on

None.

## Proof depends on

None.

## Expansion

The cell problem is uniquely solvable up to constants by the Fredholm alternative, because the right side has zero fluid average and the boundary data are compatible; incompressibility and $u\cdot n=0$ make the advection term skew-adjoint. Moments of the position are computed by Brenner's method: the reduced probability on the torus $Y_f$ converges exponentially to the uniform density, which gives the drift $\bar U$, and the second moment is controlled by the corrector $\chi$, whose ergodic averages yield $2\bar D^*t$. Symmetry is built into the formula, and $\xi^{\mathsf T}\bar D^*\xi=D\langle|\xi+\nabla(\xi\cdot\chi)|^2\rangle$ vanishes only if $\xi\cdot x+\xi\cdot\chi$ is constant on the connected set $\Omega_f$, which is impossible for $\xi\ne0$ since $\chi$ is periodic. The Taylor–Aris case solves the one-dimensional radial cell problem explicitly. Prerequisites are Fredholm theory for the periodic advection–diffusion operator with Neumann data, spectral-gap convergence on the torus, and the central limit theorem for diffusions with periodic coefficients.

## Sources

- [H. Brenner, Dispersion resulting from flow through spatially periodic porous media, Phil. Trans. R. Soc. Lond. A 297 (1980) 81–133](https://doi.org/10.1098/rsta.1980.0205)
