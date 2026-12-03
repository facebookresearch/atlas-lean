# Monotonicity and mean logarithm of the periodized Gaussian

Let $g \ge 1$, $Y$ a real symmetric positive definite $g \times g$ matrix, $\psi_Y$ the distance
to $\mathbb{Z}^g$ for the norm $\lVert \cdot \rVert_Y$
([Distance to the integer lattice for a positive definite matrix](distance-to-the-integer-lattice.md)),
and $f_Y$ the [periodized Gaussian](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md). Let $\nu$ be the Lebesgue measure on
$\mathbb{R}^g$ and $F = [0, 1]^g$.

1. For every $x \in \mathbb{R}^g$ the function $\mathbb{R}_+^* \to \mathbb{R}$, $t \mapsto f_Y(t;
   x) \exp\bigl(\pi t \psi_Y(x)^2\bigr)$, is nonincreasing.
2. For every $t > 0$, $\int_F \log f_Y(t; x) \, d\nu(x) \le -\frac{g}{2} \log t$.

This is Autissier's Lemme 2.3 ($\alpha$ and $\beta$). For the first part, $f_Y(t; x) \exp(\pi t
\psi_Y(x)^2) = \sqrt{\det Y} \sum_m \exp\bigl(-\pi t (\lVert x - m \rVert_Y^2 - \psi_Y(x)^2)\bigr)$
is a sum of nonincreasing exponentials, since $\lVert x - m \rVert_Y \ge \psi_Y(x)$. For the
second, Jensen's inequality for the concave logarithm and the probability measure $\nu$ on $F$,
then the unfolding of the sum over $\mathbb{Z}^g$ into an integral over $\mathbb{R}^g$, give

$$\int_F \log f_Y(t; x) \, d\nu(x) \le \log \int_F f_Y(t; x) \, d\nu(x) = \log \Bigl[\sqrt{\det
Y} \int_{\mathbb{R}^g} \exp\bigl(-\pi t \lVert x \rVert_Y^2\bigr) \, d\nu(x)\Bigr] = -\frac{g}{2}
\log t.$$

## Depends on

- [Distance to the integer lattice for a positive definite matrix](distance-to-the-integer-lattice.md),
  for $\psi_Y$
- [The periodized Gaussian of a positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: Lemme 2.3 and its proof, pp. 3–4. The published version,
  Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
