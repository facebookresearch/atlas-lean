# Lax entropy condition for scalar conservation laws

For a one-dimensional scalar conservation law with strictly convex flux, the Lax entropy condition selects physically admissible shocks by requiring characteristics on both sides to impinge into the discontinuity curve.

Let $f \in C^2(\mathbb{R})$ be strictly convex ($f''(u) > 0$ for all $u \in \mathbb{R}$), and let $u$ be a piecewise $C^1$ weak solution of $u_t + f(u)_x = 0$ with jump discontinuity across a $C^1$ curve $x = \gamma(t)$ having left and right traces $u_-(t) \ne u_+(t)$ and speed $s(t) = \dot{\gamma}(t) = (f(u_+(t)) - f(u_-(t))) / (u_+(t) - u_-(t))$. The shock satisfies the Lax entropy condition at time $t$ if

$$
f'\bigl(u_-(t)\bigr) > s(t) > f'\bigl(u_+(t)\bigr).
$$

Under strict convexity $f'' > 0$, this condition is equivalent to $u_-(t) > u_+(t)$. For general nonconvex $C^1$ fluxes, the oriented Oleinik E-condition requires that for every $u$ strictly between $u_-$ and $u_+$,

$$
\frac{f(u) - f(u_-)}{u - u_-} \ge s \ge \frac{f(u) - f(u_+)}{u - u_+},
$$

meaning the graph of $f$ lies on or below the chord joining $(u_-, f(u_-))$ and $(u_+, f(u_+))$ when $u_- > u_+$, and on or above the chord when $u_- < u_+$.

## Depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)

## Sources

- [P. D. Lax, Hyperbolic systems of conservation laws II, *Comm. Pure Appl. Math.* 10 (1957), 537–566](https://doi.org/10.1002/cpa.3160100406), Section 2, pp. 544–545.
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 3.4.1, pp. 142–143.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 8.4, pp. 255–258.
