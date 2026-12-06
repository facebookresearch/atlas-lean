# Bost's bound by integrals of theta functions

Let $k$ be a number field and $A$ an
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $k$ with a principal [polarization](../../polarization.md) $L$. For each embedding
$\sigma \colon k \hookrightarrow \mathbb{C}$, let $\tau_\sigma$ be the point of Siegel's
fundamental domain with $(A_\sigma, L_\sigma)$ isomorphic, as a principally polarized complex
abelian variety, to $\mathbb{C}^g / (\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$
([complex uniformization](complex-uniformization-and-riemann-form.md)), let $y_\sigma =
\operatorname{Im} \tau_\sigma$, and define $F_\sigma \colon \mathbb{C}^g \to \mathbb{C}$ by

$$F_\sigma(\tau_\sigma p + q) = \det(2 y_\sigma)^{1/4} \sum_{n \in \mathbb{Z}^g} \exp\bigl(i \pi\,
{}^t(n + p)\, \tau_\sigma (n + p) + 2 i \pi\, {}^t n q\bigr) \qquad (p, q \in \mathbb{R}^g).$$

Let $h(A) = h_F(A) + \frac{g}{2} \log \pi$, with $h_F$ the
[stable Faltings height](../../stable-faltings-height/faltings-height.md), and $a = -\bigl(h(A) +
\frac{g}{2} \log (2\pi)\bigr) / 2$. Then

$$a \le \frac{1}{[k : \mathbb{Q}]} \sum_{\sigma \colon k \hookrightarrow \mathbb{C}}
\int_{(\mathbb{R}^g / \mathbb{Z}^g)^2} \log \lvert F_\sigma(\tau_\sigma p + q) \rvert \, dp \, dq.$$

This is Théorème 8.1 of Gaudron and Rémond, *Théorème des périodes et degrés minimaux
d'isogénies*, the theorem of Bost that Autissier uses as his Théorème 3.1. Gaudron and Rémond write
that it is stated in Bost's notes and taken up by Graftieaux, and prove it in the appendix of their
article.

Their proof, for a real number $X$, puts $f_{X, \sigma}(p, q) = \max\bigl(-X, \log \lvert
F_\sigma(\tau_\sigma p + q) \rvert\bigr)$, a
[continuous function on the torus](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/exists-continuous-trunc-log-normalized-t.md)
$(\mathbb{R}^g / \mathbb{Z}^g)^2$, so that its averages over the grid $(N^{-1} \mathbb{Z}^g /
\mathbb{Z}^g)^2$ converge to its integral ([Riemann sums on the
torus](../../../../MeasureTheory/integration/integrals-of-periodic-functions/tendsto-riemann-sum.md),
over the [fundamental domain](../../../../MeasureTheory/integration/integrals-of-periodic-functions/tendsto-riemann-sum-pi-ico.md)
$[0, 1)^{2g}$). After a finite extension over which the points of $A[N]$ are rational, the pairs
$(p, q)$ of the logarithms of these points run exactly through that grid for each $\sigma$. Fix a
symmetric representative of $L$ over $k$, after a finite extension, with divisor $E$, and for each
$\sigma$ an identification of principally polarized varieties of $A_\sigma$ with $\mathbb{C}^g /
(\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$. Let $c_\sigma = \tau_\sigma p_\sigma + q_\sigma$,
$p_\sigma, q_\sigma \in \{0, \frac{1}{2}\}^g$, be the two-torsion point of
[the translated form of Lemme 8.3](neron-tate-height-and-normalized-theta-at-a-point.md), so that
$E_\sigma$ is the image of the zero set of $z \mapsto F_\sigma(z + c_\sigma)$. No source cited here
states this step. Gaudron and Rémond choose the identification with $c_\sigma = 0$ for every
$\sigma$, which need not exist; the argument here allows any $c_\sigma$ and takes $N$ even. For even
$N$ the translation by $(p_\sigma, q_\sigma)$ permutes the grid, so the translated pairs $(p +
p_\sigma, q + q_\sigma)$ of the points of $A[N]$ also run exactly through it, the grid average of
$f_{X, \sigma}$ is its average at the translated pairs, and the Riemann sums converge along the even
integers. No source cited here states this step. At a point of $A[N]$ off $E$, with logarithms
$z_\sigma$, the average over $\sigma$ of $\log \lvert F_\sigma(z_\sigma + c_\sigma) \rvert$ is at
least $a$ (the translated form of Lemme 8.3, the
[Néron–Tate height](../../../not-yet-classified/abelian-arithmetic-heights/neron-tate-height.md) of
a torsion point being $0$), at every point $f_{X, \sigma} \ge -X$, and the number $t_N$ of points of
$A[N]$ on $E$ is $O(N^{2g - 2})$ ([torsion points on the
divisor](torsion-points-on-a-symmetric-theta-divisor.md)). Letting $N \to \infty$ through the even
integers gives $a \le \frac{1}{[k : \mathbb{Q}]} \sum_\sigma \int f_{X, \sigma}$ for every $X$, and
monotone convergence as $X \to \infty$ gives the theorem
([the limit of the truncated integrals](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/le-average-integral-log-enorm-normalized.md)).

## Depends on

- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)
- [Polarization](../../polarization.md), for principal polarizations
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Complex uniformization, Riemann form and injectivity diameter](complex-uniformization-and-riemann-form.md),
  for the period matrices $\tau_\sigma$

## Proof depends on

- [The Néron–Tate height and a translated normalized theta function at a point](neron-tate-height-and-normalized-theta-at-a-point.md)
  (the translated form of Lemme 8.3)
- [Number of torsion points on a symmetric theta divisor](torsion-points-on-a-symmetric-theta-divisor.md),
  for $t_N = O(N^{2g - 2})$
- [The Néron–Tate height of an abelian variety over a number field](../../../not-yet-classified/abelian-arithmetic-heights/neron-tate-height.md),
  which vanishes at the torsion points
- [The truncated logarithm of `|F_τ|` is a continuous function on the torus](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/exists-continuous-trunc-log-normalized-t.md),
  for $f_{X, \sigma}$
- [Riemann sums on the torus](../../../../MeasureTheory/integration/integrals-of-periodic-functions/tendsto-riemann-sum.md)
- [Riemann sums on the torus, over the fundamental domain](../../../../MeasureTheory/integration/integrals-of-periodic-functions/tendsto-riemann-sum-pi-ico.md)
- [The truncated theta integrals bound the integral of `log |F_τ|`](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/le-average-integral-log-enorm-normalized.md),
  for the limit $X \to \infty$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; arXiv:1105.1230 version 1, the
  version read, <https://arxiv.org/abs/1105.1230v1>: §8, Théorème 8.1 and the function
  $F_\sigma$, p. 34, the choice of the symmetric representative and of the identification, p. 35,
  and the proof of Théorème 8.1, pp. 36–37; the height $h(A)$, Définition 2.1
  and the relation $h_F(A) = h(A) - \frac{g}{2} \log \pi$, §2.3, pp. 6–7.
- P. Autissier, *Un lemme matriciel effectif*, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>; arXiv:1104.5644 version 1, the version read,
  <https://arxiv.org/abs/1104.5644v1>: Théorème 3.1 (Bost), p. 5, whose proof refers to the
  appendix of Gaudron and Rémond.
