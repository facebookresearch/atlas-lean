# Bound for the mean logarithm of the periodized Gaussian

Let $g \ge 1$, $Y$ a real symmetric positive definite $g \times g$ matrix, $\lambda_1(Y^{-1}) =
\min_{m \in \mathbb{Z}^g \setminus \{0\}} \sqrt{{}^t m Y^{-1} m}$ the first minimum of
$\mathbb{Z}^g$ for the norm of its inverse, whose square $\lambda_1(Y^{-1})^2 = \min_{m \in
\mathbb{Z}^g \setminus \{0\}} {}^t m Y^{-1} m$ is the first of the
[greedy successive minima](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/succ-min.md)
of $Y^{-1}$,
$f_Y$ the [periodized Gaussian](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md), $\nu$ the Lebesgue measure on
$\mathbb{R}^g$ and $F = [0, 1]^g$. Put $\lambda = \min\bigl(\lambda_1(Y^{-1}),
\sqrt{\pi/(3g)}\bigr)$. Then

$$\int_F \log f_Y(2; x) \, d\nu(x) \le -\frac{\pi}{6 \lambda^2} - g \log \lambda - \frac{g}{2}
\log \frac{6g}{\pi e}.$$

This is Autissier's Proposition 2.4. In the proof, let $t \in \mathopen]0, 2]$. The
[monotonicity](periodized-gaussian-monotonicity-and-mean-logarithm.md) of $t \mapsto f_Y(t; x)
\exp(\pi t \psi_Y(x)^2)$ gives $\log f_Y(2; x) \le \log f_Y(t; x) - \pi (2 - t) \psi_Y(x)^2$ for
every $x \in F$, with $\psi_Y$ the [distance to the integer lattice](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/int-lattice-dist.md).
Integrating, and using the bound for the mean logarithm of $f_Y(t; \cdot)$ from
the same page, the [mean square distance](mean-square-distance-to-the-integer-lattice.md) $\int_F
\psi_Y^2 \ge \mu(Y)^2 / 3$, with $\mu(Y)$ the
[inhomogeneous minimum](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/inhomogeneous-minimum.md),
and the
[bound](inhomogeneous-minimum-and-first-minimum-of-the-inverse.md) $2 \mu(Y) \lambda_1(Y^{-1}) \ge
1$,

$$\int_F \log f_Y(2; x) \, d\nu(x) \le -\frac{g}{2} \log t - \frac{\pi (2 - t)}{12\,
\lambda_1(Y^{-1})^2}.$$

The choice $t = 6 g \lambda^2 / \pi$, which lies in $\mathopen]0, 2]$ as $\lambda^2 \le \pi /
(3g)$, gives the result: then $-\frac{g}{2} \log t = -g \log \lambda - \frac{g}{2} \log \frac{6g}{\pi}$
and $\frac{\pi (2 - t)}{12 \lambda_1(Y^{-1})^2} = \frac{\pi}{6 \lambda^2} - \frac{g}{2}$, both
when $\lambda = \lambda_1(Y^{-1})$ and when $\lambda = \sqrt{\pi/(3g)}$, in which case $t = 2$ and
both sides vanish.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: Proposition 2.4 and its proof, p. 4. The published
  version, Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not
  read.
