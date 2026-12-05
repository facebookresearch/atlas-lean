# Exact equilibria and stability of the benchmark 0D Budyko–Sellers model

The benchmark zero-dimensional Budyko–Sellers model with piecewise-linear ice-albedo feedback has exactly three equilibria: a stable warm climate at $+19\,^\circ\mathrm{C}$, a stable snowball climate at $-32\,^\circ\mathrm{C}$, and an unstable tipping threshold at $130/31\,^\circ\mathrm{C}$ ($\approx 4.19\,^\circ\mathrm{C}$).

Let $C > 0$, $Q = 340\,\mathrm{W\,m^{-2}}$, $A = 200\,\mathrm{W\,m^{-2}}$, and $B = 2\,\mathrm{W\,m^{-2}\,K^{-1}}$, and let $\alpha : \mathbb{R} \to [0.3, 0.6]$ be the benchmark [piecewise-linear ice-albedo parameterization](piecewise-linear-ice-albedo-profile.md) with $\alpha(T) = 0.6$ for $T \le -10$, $\alpha(T) = 0.45 - 0.015\,T$ for $-10 \le T \le 10$, and $\alpha(T) = 0.3$ for $T \ge 10$. Define the net radiative forcing $F(T) = Q(1 - \alpha(T)) - (A + B\,T)$ for the [zero-dimensional Budyko–Sellers model](zero-dimensional-budyko-sellers-model.md) $C\,dT/dt = F(T)$.

Then $F$ is continuous, globally Lipschitz, and piecewise affine:

$$
F(T) =
\begin{cases}
-64 - 2T, & T \le -10, \\
-13 + \dfrac{31}{10}T, & -10 \le T \le 10, \\
38 - 2T, & T \ge 10,
\end{cases}
$$

with corner values $F(-10) = -44 < 0$ and $F(10) = +18 > 0$, and $F$ vanishes at exactly three temperatures on $\mathbb{R}$:

- **Snowball equilibrium:** $T_s = -32\,^\circ\mathrm{C} < -10$, with $F'(T_s) = -2 < 0$, which is asymptotically stable with basin of attraction $(-\infty, 130/31)$.
- **Intermediate tipping threshold:** $T_u = 130/31\,^\circ\mathrm{C} \in (-10, 10)$, with $F'(T_u) = +31/10 = +3.1 > 0$, which is linearly and nonlinearly unstable and separates the two basins.
- **Warm equilibrium:** $T_w = +19\,^\circ\mathrm{C} > 10$, with $F'(T_w) = -2 < 0$, which is asymptotically stable with basin of attraction $(130/31, +\infty)$.

Global existence and uniqueness of solutions on $[0, \infty)$ follow from the global Lipschitz continuity of $F$. Sign analysis on each subinterval gives $F(T) > 0$ on $(-\infty, -32) \cup (130/31, 19)$ and $F(T) < 0$ on $(-32, 130/31) \cup (19, +\infty)$, establishing global convergence to $T_s$ from every initial temperature below $130/31$ and to $T_w$ from every initial temperature above $130/31$.

## Depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)
- [Piecewise-linear ice-albedo parameterization](piecewise-linear-ice-albedo-profile.md)
- [Local attraction in a scalar energy-balance model](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md)

## Proof depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](zero-dimensional-budyko-sellers-model.md)
- [Piecewise-linear ice-albedo parameterization](piecewise-linear-ice-albedo-profile.md)
- [A negative derivative near an equilibrium gives the restoring sign](../stability-of-nonlinear-climate-feedback/local-sign.md)
- [Linear damping feedback has the restoring sign](../stability-of-nonlinear-climate-feedback/linear-witness.md)
- [Linear amplifying feedback has the repelling sign](../stability-of-nonlinear-climate-feedback/unstable-witness.md)
- [Local attraction in a scalar energy-balance model](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md)
- [Lyapunov's indirect method, instability](../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Sources

- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 3.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Section 2.4 (Sections 2.4.1–2.4.2), [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
- H. Kaper and H. Engler, *Mathematics and Climate*, SIAM (2013), Chapter 3, [DOI:10.1137/1.9781611972610](https://doi.org/10.1137/1.9781611972610).
