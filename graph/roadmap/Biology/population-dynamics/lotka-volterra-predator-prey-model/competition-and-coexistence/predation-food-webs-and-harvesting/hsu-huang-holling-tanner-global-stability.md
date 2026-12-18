# Hsu-Huang global stability of the Holling-Tanner predator-prey model

The unique positive equilibrium of the Holling–Tanner predator–prey model is globally asymptotically stable when it lies on the decreasing branch of the prey isocline.

Let $x' = rx\Bigl(1 - \dfrac{x}{K}\Bigr) - \dfrac{mxy}{a + x}$, $y' = sy\Bigl(1 - \dfrac{hy}{x}\Bigr)$ on $(0,\infty)^2$ with $r, K, m, a, s, h > 0$. It has a unique positive equilibrium $(x^*, y^*)$ with $y^* = x^*/h$.

**Theorem (Hsu and Huang, 1995).** If $x^* \ge (K - a)/2$, that is, the equilibrium lies to the right of the maximum of the prey isocline $y = r(1 - x/K)(a + x)/m$, then $(x^*, y^*)$ is globally asymptotically stable in $(0,\infty)^2$:

$$
x^* \ge \frac{K - a}{2} \implies \lim_{t \to \infty}\bigl(x(t), y(t)\bigr) = (x^*, y^*) \ \text{for all } (x(0), y(0)) \in (0,\infty)^2.
$$

The proof uses a Dulac function excluding periodic orbits together with a Lyapunov-type argument; outside such regions limit cycles may exist.

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Holling–Tanner (Leslie–Gower type) model and its unique positive equilibrium.
2. Dulac functions excluding periodic orbits and boundedness of solutions.
3. Global asymptotic stability by the Poincaré–Bendixson theorem.

## Sources

- [S. B. Hsu and T. W. Huang, *Global stability for a class of predator-prey systems*, SIAM J. Appl. Math. 55 (1995), 763-783](https://doi.org/10.1137/S0036139993253201)
