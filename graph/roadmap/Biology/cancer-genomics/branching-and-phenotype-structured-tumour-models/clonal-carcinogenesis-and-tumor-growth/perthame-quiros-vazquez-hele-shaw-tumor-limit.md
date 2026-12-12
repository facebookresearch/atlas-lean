# Perthame–Quiros–Vázquez Hele–Shaw free-boundary limit of tumor growth

This node covers the theorem of B. Perthame, F. Quirós, and J. L. Vázquez (2014) establishing the incompressible Hele–Shaw free-boundary limit of mechanical porous-medium models of solid tumor growth. Consider the cell density $n_m(t, x) \ge 0$ on $\mathbb{R}^d$ governed by Darcy's law with power-law pressure $p_m = \frac{m}{m-1}\, n_m^{m-1}$ ($m > 1$) and pressure-inhibited proliferation rate $G(p)$ (decreasing, vanishing at homeostatic pressure $p_H > 0$):

$$
\partial_t n_m - \nabla \cdot (n_m \nabla p_m) = n_m\, G(p_m).
$$

Perthame, Quirós, and Vázquez proved that as the stiffness exponent $m \to \infty$, the densities $n_m$ and pressures $p_m$ converge strongly in $L^1_{\mathrm{loc}}$ to a limit pair $(n_\infty, p_\infty)$ solving a geometric Hele–Shaw free-boundary problem on the tumor region $\Omega(t) = \{x : p_\infty(t, x) > 0\}$: inside $\Omega(t)$, $n_\infty = 1$ and the pressure solves the elliptic equation $-\Delta p_\infty = G(p_\infty)$ with $p_\infty|_{\partial \Omega(t)} = 0$, while the tumor boundary $\partial \Omega(t)$ advances with normal velocity $V_n = -\partial_\nu p_\infty$ (satisfying the complementarity relation $p_\infty(\Delta p_\infty + G(p_\infty)) = 0$).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weak formulation and $L^1$ / $BV$ / Aronson–Bénilan uniform-in-$m$ a priori estimates for the porous-medium tumor equation $\partial_t n_m - \nabla\cdot(n_m \nabla p_m) = n_m G(p_m)$.
2. Compactness proof extracting the incompressible limit $(n_\infty, p_\infty)$ as $m \to \infty$ satisfying $0 \le n_\infty \le 1$ and $p_\infty(1 - n_\infty) = 0$.
3. Derivation of the complementarity identity $p_\infty(\Delta p_\infty + G(p_\infty)) = 0$, uniqueness of the weak Hele–Shaw solution, and normal boundary velocity law $V_n = -\partial_\nu p_\infty$.

## Sources

- B. Perthame, F. Quirós, and J. L. Vázquez, "The Hele–Shaw asymptotics for mechanical models of tumor growth", *Archive for Rational Mechanics and Analysis* 212 (2014), 93–127.
