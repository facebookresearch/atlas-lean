# Perthame–Quiros–Vázquez Hele–Shaw free-boundary limit of tumor growth

This node covers the theorem of B. Perthame, F. Quirós, and J. L. Vázquez (2014) on the incompressible (Hele–Shaw) limit of mechanical porous-medium models of solid tumor growth. Consider the cell density $n_m(t, x) \ge 0$ on $\mathbb{R}^d$ moving by Darcy's law with power-law pressure $p_m = \frac{m}{m-1}\, n_m^{m-1}$ ($m > 1$) and proliferating at the pressure-limited rate $G(p)$:

$$
\partial_t n_m - \nabla \cdot (n_m \nabla p_m) = n_m\, G(p_m).
$$

Assume that $G$ is $C^1$ with $G' < 0$ and $G(p_H) = 0$ at a homeostatic pressure $p_H > 0$, and that the initial data $n_m^0 \ge 0$ satisfy $p_m(n_m^0) \le p_H$, have a uniform bound on their total variation, are supported in a fixed ball, and converge in $L^1(\mathbb{R}^d)$ to a limit $n_\infty^0$. Perthame, Quirós, and Vázquez proved (arXiv version, Theorems 2.1, 2.3 and 2.4) that as the stiffness exponent $m \to \infty$, along the whole family, $n_m \to n_\infty$ and $p_m \to p_\infty$ strongly in $L^1((0, T) \times \mathbb{R}^d)$ for every $T > 0$, where the limit is the weak solution of the Hele–Shaw problem

$$
\partial_t n_\infty = \Delta p_\infty + n_\infty G(p_\infty) \ \text{ in } \mathcal{D}'((0, \infty) \times \mathbb{R}^d), \qquad 0 \le n_\infty \le 1, \quad 0 \le p_\infty \le p_H, \quad p_\infty (1 - n_\infty) = 0,
$$

with $n_\infty(0) = n_\infty^0$, $\nabla p_\infty \in L^2((0, T) \times \mathbb{R}^d)$, and the complementarity relation $p_\infty\bigl(\Delta p_\infty + G(p_\infty)\bigr) = 0$ in its integrated form $\int \bigl(-|\nabla p_\infty|^2 + p_\infty G(p_\infty)\bigr)\,dx = 0$ for almost every $t > 0$. The geometric Hele–Shaw problem is only the formal reading of this limit for smooth patch solutions $n_\infty = \mathbf{1}_{\Omega(t)}$: there $-\Delta p_\infty = G(p_\infty)$ in the tumor $\Omega(t) = \{p_\infty(t) > 0\}$, $p_\infty = 0$ on $\partial\Omega(t)$, and the boundary moves with normal velocity $V_n = -\partial_\nu p_\infty$. As the authors note, unlike the classical Hele–Shaw problem, this geometric motion does not fully describe the limit dynamics, for example where the tumor meets regions with $n_\infty < 1$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weak formulation and $L^1$ / $BV$ / Aronson–Bénilan uniform-in-$m$ a priori estimates for the porous-medium tumor equation $\partial_t n_m - \nabla\cdot(n_m \nabla p_m) = n_m G(p_m)$.
2. Compactness proof extracting the incompressible limit $(n_\infty, p_\infty)$ as $m \to \infty$ satisfying $0 \le n_\infty \le 1$, $p_\infty(1 - n_\infty) = 0$ and the limit equation in distributions.
3. Derivation of the complementarity relation $p_\infty(\Delta p_\infty + G(p_\infty)) = 0$ in integrated form and uniqueness of the weak limit; the normal velocity law $V_n = -\partial_\nu p_\infty$ only as the formal reading for smooth patch solutions.

## Sources

- B. Perthame, F. Quirós, and J. L. Vázquez, "The Hele–Shaw asymptotics for mechanical models of tumor growth", *Archive for Rational Mechanics and Analysis* 212 (2014), 93–127; arXiv:1301.2612.
