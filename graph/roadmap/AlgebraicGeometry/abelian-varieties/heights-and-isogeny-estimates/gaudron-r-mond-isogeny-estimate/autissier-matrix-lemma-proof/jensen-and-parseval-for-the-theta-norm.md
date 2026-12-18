# Jensen's inequality and Parseval's formula for the norm of the theta function

Let $g$ be a natural number and $\Omega$ a symmetric complex $g \times g$ matrix whose imaginary part $Y =
\operatorname{Im} \Omega$ is positive definite. Let $\theta_\Omega(z) = \sum_{n \in \mathbb{Z}^g}
\exp\bigl(i\pi\, {}^t n \Omega n + 2 i \pi\, {}^t n z\bigr)$ be its theta function and, for $z \in
\mathbb{C}^g$ with $w = \operatorname{Im} z$,

$$\lVert s \rVert(z) = \sqrt[4]{\det Y} \exp\bigl(-\pi\, {}^t w\, Y^{-1} w\bigr) \lvert
\theta_\Omega(z) \rvert.$$

Let $f_Y$ be the [periodized Gaussian](../../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md), $\nu$ the Lebesgue measure on
$\mathbb{R}^g$ and $F = [0, 1]^g$. Then for every $y \in \mathbb{R}^g$

$$\int_F \log \lVert s \rVert^2(x + \Omega y) \, d\nu(x) \le \log f_Y(2; y),$$

the left side being defined in $[-\infty, +\infty)$, as the integrand is bounded above. Here
$\log 0 = -\infty$, and the integral of a function $\ell$ on $F$ with values in $[-\infty,
+\infty)$ is $\int_F \ell^+ \, d\nu - \int_F \ell^- \, d\nu$, with $\ell^+ = \max(\ell, 0)$ and
$\ell^- = \max(-\ell, 0)$, the integral of $\ell^+$ being finite.

Autissier proves this for $y \in F$ by Jensen's inequality for the concave logarithm and the
probability measure $\nu$ on $F$, followed by Parseval's formula:

$$\int_F \log \lVert s \rVert^2(x + \Omega y) \, d\nu(x) \le \log \int_F \lVert s \rVert^2(x +
\Omega y) \, d\nu(x) = \log \Bigl[\sqrt{\det Y} \sum_{n \in \mathbb{Z}^g} \exp\bigl(-2\pi\, {}^t(y
+ n) Y (y + n)\bigr)\Bigr] = \log f_Y(2; y);$$

the same computation holds for every $y$.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.2, the theta function and the metric, p. 5, and the
  inequality, p. 6. The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
