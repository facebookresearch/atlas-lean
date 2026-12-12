# Friedman-Reitich theorem on existence, uniqueness and asymptotic stability of the radial stationary tumour

For the radially symmetric free-boundary tumour model with a diffusing nutrient, solutions are global and unique, the stationary radius is unique, and for small nutrient diffusion time every solution converges to it.

Let $c > 0$, $\bar\sigma, \tilde\sigma, \mu > 0$, and consider $c\sigma_t = \Delta\sigma - \sigma$ in $\{\lvert x\rvert < R(t)\} \subset \mathbb{R}^3$, $\sigma = \bar\sigma$ on $\lvert x\rvert = R(t)$, with radial $\sigma$ and $R^2 R' = \mu\int_0^{R} (\sigma - \tilde\sigma) r^2\,dr$, for initial data $R(0) > 0$ and $\sigma(\cdot, 0) \ge 0$ continuous with compatible boundary values.

**Theorem (Friedman–Reitich 1999).** Under the hypotheses above there is a unique global solution. If $\bar\sigma \le \tilde\sigma$ then $R(t) \to 0$; if $\bar\sigma > \tilde\sigma$ there is a unique stationary solution $(\sigma_s, R_s)$, $R_s > 0$, and there is $c_0 > 0$ such that for $0 < c < c_0$

$$
\lim_{t \to \infty} R(t) = R_s, \qquad \lim_{t \to \infty} \sup_{\lvert x\rvert < R(t)} \lvert \sigma(x, t) - \sigma_s(\lvert x\rvert) \rvert = 0 .
$$

The stationary radius solves $3(R_s\coth R_s - 1)/R_s^2 = \tilde\sigma/\bar\sigma$, and the restriction to small $c$ makes the nutrient relax faster than the boundary moves.

## Depends on

None.

## Proof depends on

- [Byrne-Chaplain theorem on growth and stability of nonnecrotic avascular tumours with and without inhibitors](byrne-chaplain-nonnecrotic-tumour-growth-with-inhibitors.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Radial free-boundary formulation and transformation to a fixed domain
2. Global existence and uniqueness by contraction and a priori bounds
3. Stationary problem and asymptotic stability for small nutrient diffusion time

## Sources

- [A. Friedman and F. Reitich, *Analysis of a mathematical model for the growth of tumors*, J. Math. Biol. 38 (1999), 262-284](https://doi.org/10.1007/s002850050149)
