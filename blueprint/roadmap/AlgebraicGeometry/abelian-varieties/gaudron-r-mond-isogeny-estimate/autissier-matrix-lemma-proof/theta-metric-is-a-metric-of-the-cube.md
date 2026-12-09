# The metric of the cube on the theta divisor

Let $(A; L)$ be a principally [polarized](../../polarization.md) complex
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
of dimension $g \ge 1$, and fix $\Omega$ and the isomorphism $A(\mathbb{C}) \simeq \mathbb{C}^g /
(\mathbb{Z}^g + \Omega \mathbb{Z}^g)$ of
[the reduced period matrix](reduced-period-matrix-of-a-principal-polarization.md), under which $L$ is
induced by $\Theta = \operatorname{div}(\theta_\Omega)$ for the
[Riemann theta function](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/riemann-theta.md)

$$\theta_\Omega(z) = \sum_{n \in \mathbb{Z}^g} \exp\bigl(i \pi\, {}^t n \Omega n + 2 i \pi\, {}^t n
z\bigr) \qquad (z \in \mathbb{C}^g).$$

Put $Y = \operatorname{Im} \Omega$ and $\mathcal{L} = \mathcal{O}_A(\Theta)$, let $s$ be the global
section of $\mathcal{L}$ defined by $\Theta$, and let $\nu_1$ be the Haar measure of mass $1$ on
$A(\mathbb{C})$. The metric $\lVert \cdot \rVert$ on $\mathcal{L}$ defined by

$$\lVert s \rVert(z) = \det(Y)^{1/4} \exp\bigl(-\pi\, {}^t y\, Y^{-1} y\bigr) \lvert \theta_\Omega(z)
\rvert \qquad (z = x + i y \in \mathbb{C}^g)$$

is a [metric of the cube](cubist-metric-on-a-line-bundle-over-a-complex-abelian-variety.md) on
$\mathcal{L}$, and

$$\log \int_{A(\mathbb{C})} \lVert s \rVert^2 \, d\nu_1 = -\frac{g}{2} \log 2.$$

Autissier attributes this to L. Moret-Bailly, *Sur l'équation fonctionnelle de la fonction thêta de
Riemann*, Compositio Math. 75 (1990), §3.

Gaudron and Rémond write the cubist metric through theta functions: if $\vartheta$ is the theta
function associated with a section $s \in H^0(A, L^{\otimes n}) \otimes_\sigma \mathbb{C}$, then
$\lVert s(x) \rVert_{\mathrm{cub}, \sigma} = \lvert \vartheta(z) \rvert \exp\bigl(-\frac{\pi}{2} n
\lVert z \rVert_{L, \sigma}^2\bigr)$ for every $x = \exp_{A_\sigma}(z) \in A_\sigma$. Their appendix
works with the function $F_\sigma$ of a period matrix $\tau_\sigma$ in Siegel's fundamental domain,
whose
[`L²` norm is $1$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-norm-sq-normalized-theta.md)
(Lemme 8.2 (1)).

## Depends on

- [Polarization](../../polarization.md), for principal polarizations
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md),
  for complex abelian varieties
- [The cubist metric of a line bundle on a complex abelian variety](cubist-metric-on-a-line-bundle-over-a-complex-abelian-variety.md),
  for metrics of the cube
- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md),
  for $\Omega$, the isomorphism $A(\mathbb{C}) \simeq \mathbb{C}^g / (\mathbb{Z}^g + \Omega
  \mathbb{Z}^g)$ and $\Theta$
- [Riemann Theta](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/riemann-theta.md),
  for $\theta_\Omega$

## Proof depends on

- [The `L²` normalization of the norm of the theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-theta-norm-sq-mul-vec-add.md),
  for $\log \int \lVert s \rVert^2 \, d\nu_1 = -\frac{g}{2} \log 2$

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.2, p. 5 (the section $s$ of $\mathcal{O}_A(\Theta)$, its
  metric, "C'est une métrique du cube sur $\mathcal{L}$ (voir §3 de [13])", and $\ln \int \lVert s
  \rVert^2 d\nu_1 = -\frac{g}{2} \ln 2$); §3.1, p. 4 (the Haar measure $\nu_1$ of mass $1$). The
  published version, Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was
  not read.
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, read in the
  version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: §6.1, (3), p. 17 (the
  cubist metric through theta functions); §8, Lemme 8.2 (1), p. 34, with its proof, p. 35. The
  published version, Comment. Math. Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>,
  was not read.
