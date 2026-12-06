# Bost's lower bound for the height by Autissier's invariant

Let $K$ be a number field and $(A, L)$ a principally [polarized](../../polarization.md)
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $K$. For each embedding $\sigma \colon K \hookrightarrow \mathbb{C}$, let
$I(A_\sigma; L_\sigma)$ be [Autissier's invariant](invariant-i.md) of the principally polarized
complex abelian variety $(A_\sigma, L_\sigma)$,

$$I(A_\sigma; L_\sigma) = -\int_{A_\sigma(\mathbb{C})} \log \lVert s \rVert \, d\nu_1 + \frac{1}{2}
\log \int_{A_\sigma(\mathbb{C})} \lVert s \rVert^2 \, d\nu_1,$$

for $\nu_1$ the Haar probability measure on $A_\sigma(\mathbb{C})$, a nonzero section $s$ of an
ample invertible sheaf defining $L_\sigma$ and a cube metric $\lVert \cdot \rVert$ on that sheaf.
Then

$$h_F(A) \ge -\frac{g}{2} \log (2 \pi^2) + \frac{2}{[K : \mathbb{Q}]} \sum_{\sigma \colon K
\hookrightarrow \mathbb{C}} I(A_\sigma; L_\sigma),$$

where $h_F(A)$ is the [stable Faltings height](../../stable-faltings-height/faltings-height.md) in
Faltings' normalization (Autissier's $h_{Fa}$). In the normalization $h(A) = h_F(A) + \frac{g}{2}
\log \pi$ of Gaudron and Rémond the bound reads $h(A) \ge -\frac{g}{2} \log (2\pi) + \frac{2}{[K :
\mathbb{Q}]} \sum_\sigma I(A_\sigma; L_\sigma)$.

This is Autissier's Théorème 3.1, which he attributes to Bost and whose proof he refers to the
appendix of Gaudron and Rémond. There it is
[Théorème 8.1](bost-bound-by-theta-integrals.md), written with the function $F_\sigma(\tau_\sigma p + q)
= \det(2 y_\sigma)^{1/4} \sum_{n \in \mathbb{Z}^g} \exp\bigl(i\pi\, {}^t(n + p) \tau_\sigma (n + p) +
2 i \pi\, {}^t n q\bigr)$ of a period matrix $\tau_\sigma$ of $(A_\sigma, L_\sigma)$ in Siegel's
fundamental domain, $y_\sigma = \operatorname{Im} \tau_\sigma$, as $-\frac{1}{2}\bigl(h(A) +
\frac{g}{2} \log (2\pi)\bigr) \le \frac{1}{[K : \mathbb{Q}]} \sum_\sigma \int_{(\mathbb{R}^g /
\mathbb{Z}^g)^2} \log \lvert F_\sigma(\tau_\sigma p + q) \rvert \, dp \, dq$. The two forms agree:
in the coordinates $z = \tau_\sigma p + q$ the Haar probability measure of $A_\sigma(\mathbb{C})$
is $dp \, dq$; Autissier's metric of the cube on the theta section (p. 5), $\lVert s \rVert(z) =
\det(y_\sigma)^{1/4} \exp\bigl(-\pi\, {}^t(\operatorname{Im} z)\, y_\sigma^{-1}
(\operatorname{Im} z)\bigr) \lvert \theta_{\tau_\sigma}(z) \rvert$, satisfies $\lvert F_\sigma
\rvert = 2^{g/4} \lVert s \rVert$ ([the square of the norm of the theta
function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/theta-norm-sq-eq-two-rpow-mul-norm-sq-no.md));
$I$ does not change when the metric is multiplied by a constant; and $\int \lvert F_\sigma \rvert^2
\, dp \, dq = 1$ (Gaudron and Rémond, Lemme 8.2 (1), pp. 34–35; [the `L²` normalization of
`F_τ`](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-norm-sq-normalized-theta.md)).
Hence $I(A_\sigma; L_\sigma) = -\int \log \lvert F_\sigma \rvert \, dp \, dq$, and Théorème 8.1 is
the bound above.

The bound depends only on the complex fibres through $I$, and Gaudron and Rémond deduce from
Théorème 8.1 [Bost's lower bound](../../stable-faltings-height/bost-lower-bound.md) $h(A) \ge
-\frac{1}{2} g \log (2\pi)$ for every abelian variety (Corollaire 8.4, p. 37).

## Depends on

- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)
- [Polarization](../../polarization.md), for principal polarizations
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $K$
- [Autissier's invariant of a principally polarized complex abelian variety](invariant-i.md)

## Proof depends on

- [Bost's bound by integrals of theta functions](bost-bound-by-theta-integrals.md)
- [Complex uniformization, Riemann form and injectivity diameter](complex-uniformization-and-riemann-form.md),
  for the period matrix $\tau_\sigma$ in Siegel's fundamental domain
- [The square of the norm of the theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/theta-norm-sq-eq-two-rpow-mul-norm-sq-no.md),
  for $\lvert F_\sigma \rvert = 2^{g/4} \lVert s \rVert$
- [The `L²` normalization of `F_τ`](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/integral-norm-sq-normalized-theta.md),
  for $\int \lvert F_\sigma \rvert^2 \, dp \, dq = 1$

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the definition of $I(A; L)$, p. 4; the definition of
  $h_{Fa}$ and Théorème 3.1 (Bost), p. 5; the theta section and its metric of the cube, §3.2,
  p. 5. The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, read in the
  version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: the appendix, §8,
  Théorème 8.1, p. 34, Lemme 8.2 and its proof, pp. 34–35, and Corollaire 8.4, p. 37.
