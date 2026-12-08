# Yudovich global well-posedness and double-exponential bound for 2D Euler

In two dimensions, transport of scalar vorticity yields global existence and uniqueness of weak solutions for bounded integrable initial vorticity, with every smooth solution obeying an a priori double-exponential upper bound on its vorticity gradient.

**Theorem (Yudovich; Wolibner).** Let $\Omega$ be a smooth bounded simply connected domain in $\mathbb{R}^2$ (with impermeable boundary $u \cdot \mathbf{n} = 0$ on $\partial\Omega$), or $\mathbb{R}^2$ (with zero total circulation $\int_{\mathbb{R}^2} \omega_0 \, dx = 0$ so that $u_0 \in L^2(\mathbb{R}^2)$), or the two-torus $\mathbb{T}^2$ (with mean-zero vorticity).

1. **Global existence and uniqueness:** For any initial divergence-free velocity $u_0 \in L^2(\Omega; \mathbb{R}^2)$ whose scalar vorticity satisfies $\omega_0 \in L^1(\Omega) \cap L^\infty(\Omega)$, there exists a unique global weak solution $u \in L^\infty_{\mathrm{loc}}([0, \infty); L^2(\Omega))$ of the two-dimensional incompressible Euler equations with $\omega \in L^\infty([0, \infty); L^1(\Omega) \cap L^\infty(\Omega))$, conserving $\|\omega(t)\|_{L^p(\Omega)} = \|\omega_0\|_{L^p(\Omega)}$ for every $1 \le p \le \infty$.
2. **Double-exponential gradient upper bound:** If moreover $\omega_0 \in C^{1}(\overline{\Omega})$, then $\omega(\cdot, t) \in C^1(\overline{\Omega})$ for all $t \ge 0$, and there exist constants $C_1, C_2 > 0$ depending only on $\Omega$ such that

$$
\|\nabla \omega(t)\|_{L^\infty(\Omega)} \le \left( \|\nabla \omega_0\|_{L^\infty(\Omega)} + e \right)^{\exp(C_1 \|\omega_0\|_{L^\infty(\Omega)} t)} \cdot C_2
$$

for all $t \ge 0$.

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Sources

- V. I. Yudovich, *Non-stationary flow of an ideal incompressible liquid*, USSR Comput. Math. Math. Phys. 3(6) (1963), 1407–1456, [DOI:10.1016/0041-5553(63)90247-7](https://doi.org/10.1016/0041-5553(63)90247-7).
- A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press (2002), Chapter 8, Sections 8.1–8.2, Theorem 8.1, [DOI:10.1017/cbo9780511613203](https://doi.org/10.1017/cbo9780511613203).
