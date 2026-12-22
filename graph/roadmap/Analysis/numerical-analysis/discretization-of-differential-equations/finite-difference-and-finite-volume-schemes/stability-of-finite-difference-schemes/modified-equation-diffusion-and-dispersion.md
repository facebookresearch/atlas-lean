# Modified equation analysis of numerical diffusion and dispersion

Expanding a finite-difference advection scheme in Taylor series and replacing higher time derivatives via the leading PDE yields the modified equation, exposing numerical dissipation in first-order upwind and numerical dispersion in second-order Lax–Wendroff.

Consider the linear 1D advection equation $u_t + a u_x = 0$ with constant speed $a > 0$, fixed Courant number $\nu = a \Delta t / \Delta x > 0$, and a smooth family of functions $v \in C^\infty(\mathbb{R} \times [0, T])$ whose derivatives up to order $5$ are bounded uniformly in $\Delta x$ and that satisfies the discrete stencil identically for all $(x, t) \in \mathbb{R} \times [0, T - \Delta t]$ (with $\Delta t = \nu \Delta x / a$).

1. (**First-order upwind**) The scheme $v(x, t + \Delta t) = v(x, t) - \nu (v(x, t) - v(x - \Delta x, t))$ satisfies the diffusive modified PDE

$$
v_t + a v_x = \frac{a \Delta x}{2} (1 - \nu) v_{xx} + O(\Delta x^2).
$$

The leading error term has diffusion coefficient $\frac{1}{2} a \Delta x (1 - \nu)$, which is nonnegative (stabilizing numerical viscosity) precisely under the CFL condition $0 \le \nu \le 1$, and negative (backward heat instability) when $\nu > 1$.

2. (**Lax–Wendroff**) The scheme $v(x, t + \Delta t) = v(x, t) - \frac{\nu}{2}(v(x + \Delta x, t) - v(x - \Delta x, t)) + \frac{\nu^2}{2}(v(x + \Delta x, t) - 2 v(x, t) + v(x - \Delta x, t))$ cancels the $v_{xx}$ term and satisfies the dispersive modified PDE

$$
v_t + a v_x = -\frac{a \Delta x^2}{6} (1 - \nu^2) v_{xxx} + O(\Delta x^3),
$$

explaining the dispersive trailing oscillations near discontinuities for second-order schemes.

## Depends on

- [CFL condition: numerical domain of dependence must contain the true one](../cfl-condition-numerical-domain-of-dependence-must-contain-th.md)
- [Second-order accuracy and stability of the Lax–Wendroff scheme](lax-wendroff-scheme-for-linear-advection.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- [R. F. Warming and B. J. Hyett, The modified equation approach to the stability and accuracy analysis of finite-difference methods, *J. Comput. Phys.* 14 (1974), 159–179](https://doi.org/10.1016/0021-9991(74)90011-4), Sections 2–4, pp. 160–170.
- [R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*, SIAM, 2007](https://doi.org/10.1137/1.9780898717839), Section 10.9, pp. 218–224.
