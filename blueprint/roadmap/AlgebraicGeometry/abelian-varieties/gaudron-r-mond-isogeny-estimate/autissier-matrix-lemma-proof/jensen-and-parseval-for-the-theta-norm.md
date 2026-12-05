# Jensen's inequality and Parseval's formula for the norm of the theta function

Let $g \ge 1$ and $\Omega$ a symmetric complex $g \times g$ matrix whose imaginary part $Y =
\operatorname{Im} \Omega$ is positive definite. Let $\theta_\Omega(z) = \sum_{n \in \mathbb{Z}^g}
\exp\bigl(i\pi\, {}^t n \Omega n + 2 i \pi\, {}^t n z\bigr)$ be its theta function and, for $z \in
\mathbb{C}^g$ with $w = \operatorname{Im} z$,

$$\lVert s \rVert(z) = \sqrt[4]{\det Y} \exp\bigl(-\pi\, {}^t w\, Y^{-1} w\bigr) \lvert
\theta_\Omega(z) \rvert.$$

Let $f_Y$ be the [periodized Gaussian](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md), $\nu$ the Lebesgue measure on
$\mathbb{R}^g$ and $F = [0, 1]^g$. Then for every $y \in \mathbb{R}^g$

$$\int_F \log \lVert s \rVert^2(x + \Omega y) \, d\nu(x) \le \log f_Y(2; y),$$

the left side being defined in $[-\infty, +\infty)$, as the integrand is bounded above.

Autissier proves this for $y \in F$ by Jensen's inequality for the concave logarithm and the
probability measure $\nu$ on $F$, followed by Parseval's formula:

$$\int_F \log \lVert s \rVert^2(x + \Omega y) \, d\nu(x) \le \log \int_F \lVert s \rVert^2(x +
\Omega y) \, d\nu(x) = \log \Bigl[\sqrt{\det Y} \sum_{n \in \mathbb{Z}^g} \exp\bigl(-2\pi\, {}^t(y
+ n) Y (y + n)\bigr)\Bigr] = \log f_Y(2; y);$$

the same computation holds for every $y$. The Lean library proves the equality in the middle, for
$\lvert F_\Omega \rvert^2 = 2^{g/2} \lVert s \rVert^2$, as `Siegel.integral_pi_Ico_norm_sq_normalizedTheta`,
with `Siegel.thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta` relating $\lVert s \rVert$, which
it writes `Siegel.thetaNorm`, to the normalized theta function $F_\Omega$; this step gets
dependency links once the pages of these declarations are written.

## Depends on

- [The periodized Gaussian of a positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.2, the theta function and the metric, p. 5, and the
  inequality, p. 6. The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
