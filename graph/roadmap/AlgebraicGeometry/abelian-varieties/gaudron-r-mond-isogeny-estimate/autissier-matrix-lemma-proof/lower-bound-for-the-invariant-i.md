# Lower bound for Autissier's invariant

Let $(A; L)$ be a principally polarized complex abelian variety of dimension $g \ge 1$, let
$\rho(A; L)$ be its [injectivity diameter](injectivity-diameter-of-a-polarization.md) and
$I(A; L)$ [Autissier's invariant](invariant-i-of-a-principal-polarization.md), and put $\rho = \min\bigl(\rho(A; L),
\sqrt{\pi/(3g)}\bigr)$. Then

$$2 I(A; L) \ge \frac{\pi}{6 \rho^2} + g \log \rho + \frac{g}{2} \log \frac{3g}{\pi e}.$$

This is the bound that Autissier proves in §3.2 (pp. 5–6) for every principally polarized complex
abelian variety, before applying his Lemme 3.2.

The proof fixes a period matrix $\Omega$ in Siegel's fundamental domain with $A(\mathbb{C}) \simeq
\mathbb{C}^g / (\mathbb{Z}^g + \Omega \mathbb{Z}^g)$ and $L$ induced by the divisor of the theta
function $\theta_\Omega$, puts $Y = \operatorname{Im} \Omega$, and computes $I(A; L)$ with the
section $s$ of $\mathcal{O}_A(\Theta)$ defined by $\Theta = \operatorname{div}(\theta_\Omega)$ and
the metric of the cube $\lVert s \rVert(z) = \det(Y)^{1/4} \exp\bigl(-\pi\, {}^t w\, Y^{-1}
w\bigr) \lvert \theta_\Omega(z) \rvert$, $w = \operatorname{Im} z$
([reduced period matrix](reduced-period-matrix-of-a-principal-polarization.md)). With $F = [0, 1]^g$ and
$\nu$ the Lebesgue measure, the Haar probability measure on $A(\mathbb{C})$ is the image of $\nu
\otimes \nu$ on $F \times F$ under $(x, y) \mapsto x + \Omega y$.

- $\log \int_{A(\mathbb{C})} \lVert s \rVert^2 \, d\nu_1 = -\frac{g}{2} \log 2$: this is the
  [normalization](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-theta-norm-sq-mul-vec-add.md)
  $\int_{F \times F} \lVert s \rVert^2(\Omega p + q) \, dp \, dq = 2^{-g/2}$, which holds for every
  $\Omega$ in the Siegel upper half space.
- By [Jensen's inequality and Parseval's formula](jensen-and-parseval-for-the-theta-norm.md),
  $2 \int_{A(\mathbb{C})} \log \lVert s \rVert \, d\nu_1 = \int_F \int_F \log \lVert s
  \rVert^2(x + \Omega y) \, d\nu(x) \, d\nu(y) \le \int_F \log f_Y(2; y) \, d\nu(y)$, with $f_Y$ the
  [periodized Gaussian](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md).
- Hence $2 I(A; L) \ge -\frac{g}{2} \log 2 - \int_F \log f_Y(2; y) \, d\nu(y)$, and the
  [bound for the mean logarithm of the periodized Gaussian](mean-logarithm-of-the-periodized-gaussian.md)
  gives $2 I(A; L) \ge \frac{\pi}{6 \lambda^2} + g \log \lambda + \frac{g}{2} \log \frac{3g}{\pi
  e}$ with $\lambda = \min\bigl(\lambda_1(Y^{-1}), \sqrt{\pi/(3g)}\bigr)$.
- Finally $\lambda = \rho$ by [Lemme 3.2](min-i-inf-sqrt-quad-form-eq-min-sqrt-suc.md).

## Depends on

- [Autissier's invariant of a principally polarized complex abelian variety](invariant-i-of-a-principal-polarization.md)
- [The injectivity diameter of a polarized complex abelian variety](injectivity-diameter-of-a-polarization.md),
  for $\rho(A; L)$

## Proof depends on

- [The `L²` normalization of the norm of the theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-theta-norm-sq-mul-vec-add.md),
  for $\log \int \lVert s \rVert^2 \, d\nu_1 = -\frac{g}{2} \log 2$
- [Jensen's inequality and Parseval's formula for the norm of the theta function](jensen-and-parseval-for-the-theta-norm.md)
- [Bound for the mean logarithm of the periodized Gaussian](mean-logarithm-of-the-periodized-gaussian.md)
- [The injectivity diameter of a reduced period matrix](min-i-inf-sqrt-quad-form-eq-min-sqrt-suc.md)
- [The periodized Gaussian of a positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/lattice-minima-of-positive-definite-matrices/periodized-gaussian.md)
- [First minimum](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md),
  for $\lambda_1(Y^{-1})$
- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md),
  for $\Omega$, $\theta_\Omega$ and the identification of $A(\mathbb{C})$
- [The Riemann form of a principal polarization in period coordinates](riemann-form-in-period-coordinates.md),
  for $H_L(\gamma, \gamma)$ at $\gamma = m + \Omega n$ in the step $\lambda = \rho$
- [The $L^2$ normalization of the norm of the theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-theta-norm-sq-mul-vec-add.md),
  for the normalization step

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.2, pp. 5–6 (the theta section and its metric, the
  normalization $\log \int \lVert s \rVert^2 d\nu_1 = -\frac{g}{2} \log 2$, p. 5; the bound for
  $2I(A; L)$, p. 6). The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
