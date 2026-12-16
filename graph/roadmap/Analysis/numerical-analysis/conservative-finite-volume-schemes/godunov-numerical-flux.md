# Godunov's finite-volume method and numerical flux

Godunov's method evolves piecewise-constant cell averages by solving the exact entropy Riemann problem at every cell interface and re-averaging the wave pattern onto the mesh at the next time level.

Let $f \in C^1(\mathbb{R})$ and let $u^\star(x / t; u_L, u_R)$ denote the unique self-similar Kružkov entropy solution of the 1D Riemann problem $u_t + f(u)_x = 0$ with initial data $u_L$ for $x < 0$ and $u_R$ for $x > 0$. Because any stationary discontinuity at $x / t = 0$ satisfies Rankine–Hugoniot with zero speed, the one-sided interface fluxes agree: $f(u^\star(0^-; u_L, u_R)) = f(u^\star(0^+; u_L, u_R))$. Define Godunov's numerical flux $F^G : \mathbb{R}^2 \to \mathbb{R}$ as this common interface flux:

$$
F^G(u_L, u_R) = f\bigl(u^\star(0^+; u_L, u_R)\bigr) = f\bigl(u^\star(0^-; u_L, u_R)\bigr).
$$

Godunov's conservative finite-volume scheme updates cell averages by

$$
U_j^{n+1} = U_j^n - \frac{\Delta t}{\Delta x} \Bigl( F^G(U_j^n, U_{j+1}^n) - F^G(U_{j-1}^n, U_j^n) \Bigr).
$$

Under the CFL condition $\frac{\Delta t}{\Delta x} \sup_{u \in [\inf U^n, \sup U^n]} |f'(u)| \le 1$, the interface fluxes remain constant on $[t_n, t_{n+1}]$ even when waves from adjacent interfaces interact after $t_n + \Delta t / 2$, so this update equals the exact cell average of the evolved Riemann solutions over $[t_n, t_{n+1}]$.

## Depends on

- [Conservative three-point finite-volume scheme and discrete mass conservation](conservative-three-point-finite-volume-scheme.md)
- [CFL condition: numerical domain of dependence must contain the true one](../cfl-condition-numerical-domain-of-dependence-must-contain-th.md)

## Proof depends on

- [Conservative three-point finite-volume scheme and discrete mass conservation](conservative-three-point-finite-volume-scheme.md)

## Sources

- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002](https://doi.org/10.1017/CBO9780511791253), Section 4.10, pp. 76–78, and Section 12.1, pp. 227–230.
