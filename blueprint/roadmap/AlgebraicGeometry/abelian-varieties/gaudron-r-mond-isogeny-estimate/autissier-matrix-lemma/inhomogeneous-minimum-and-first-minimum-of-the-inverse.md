# Inhomogeneous minimum and the first minimum of the inverse matrix

Let $g \ge 1$ and $Y$ a real symmetric positive definite $g \times g$ matrix, with inhomogeneous
minimum $\mu(Y)$ and the first minimum $\lambda_1(Y^{-1})$ of its inverse, as defined in
[Minima of the integer lattice for a positive definite matrix](lattice-minima-of-a-positive-definite-matrix.md).
Then

$$2\, \mu(Y)\, \lambda_1(Y^{-1}) \ge 1.$$

This is Autissier's Lemme 2.1. In the proof, choose $\gamma \in \mathbb{Z}^g$ with $\lVert \gamma
\rVert_{Y^{-1}} = \lambda_1(Y^{-1})$. By minimality its coordinates are coprime, so there is $m \in
\mathbb{Z}^g$ with ${}^t \gamma m = 1$. For $x = m/2$ and every $n \in \mathbb{Z}^g$,

$$1 \le \lvert 1 - 2\, {}^t \gamma n \rvert = 2 \lvert {}^t \gamma (x - n) \rvert \le 2 \lVert
\gamma \rVert_{Y^{-1}} \lVert x - n \rVert_Y = 2 \lambda_1(Y^{-1}) \lVert x - n \rVert_Y,$$

by the Cauchy–Schwarz inequality ${}^t a b \le \lVert a \rVert_{Y^{-1}} \lVert b \rVert_Y$. Hence
$2 \psi_Y(x) \lambda_1(Y^{-1}) \ge 1$, and $\mu(Y) \ge \psi_Y(x)$.

## Depends on

- [Minima of the integer lattice for a positive definite matrix](lattice-minima-of-a-positive-definite-matrix.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: Lemme 2.1 and its proof, p. 3. The published version,
  Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
