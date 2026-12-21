# Bost's bound by integrals of theta functions

Let $k$ be a number field and $A$ an
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension
$g \ge 1$ over $k$ with a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$. For each embedding
$\sigma \colon k \hookrightarrow \mathbb{C}$, let $\tau_\sigma$ be the point of Siegel's
fundamental domain with $(A_\sigma, L_\sigma)$ isomorphic, as a principally polarized complex
abelian variety, to $\mathbb{C}^g / (\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$
([reduced period matrix](reduced-period-matrix-of-a-principal-polarization.md)), let $y_\sigma =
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

Suppose one symmetric representative over a finite extension satisfies the hypothesis of Lemme 8.3
at every embedding of that field.
Their proof first fixes, after a finite extension of $k$, a symmetric representative of $L$ over
$k$, with effective divisor $E$, and for each $\sigma$ the identification of $A_\sigma$ with
$\mathbb{C}^g / (\mathbb{Z}^g + \tau_\sigma \mathbb{Z}^g)$ under which $L_\sigma$ corresponds to the
sheaf of Appell–Humbert data $(H_\sigma, \chi_\sigma)$: the choice that
[Lemme 8.3](neron-tate-height-and-normalized-theta-at-a-point.md) assumes. For a real number $X$,
it puts $f_{X, \sigma}(p, q) = \max\bigl(-X, \log \lvert F_\sigma(\tau_\sigma p + q) \rvert\bigr)$, a
[continuous function on the torus](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/exists-continuous-trunc-log-normalized-t.md)
$(\mathbb{R}^g / \mathbb{Z}^g)^2$, so that for every $\varepsilon > 0$, every large enough integer
$N$ and every $\sigma$, its average over the grid $(N^{-1} \mathbb{Z}^g / \mathbb{Z}^g)^2$ is at
most $\varepsilon$ plus its integral ([Riemann sums on the
torus](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/integrals-of-periodic-functions/tendsto-riemann-sum.md),
over the [fundamental domain](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/integrals-of-periodic-functions/tendsto-riemann-sum-pi-ico.md)
$[0, 1)^{2g}$). After a finite extension over which the points of $A[N]$ are rational, the pairs
$(p, q)$ of the logarithms of these points run exactly through that grid for each $\sigma$. At a
point of $A[N]$ off $E$, with logarithms $z_\sigma$ for these identifications, Lemme 8.3 shows that
the average over $\sigma$ of $\log \lvert F_\sigma(z_\sigma) \rvert$ is at least $a$; at every point
$f_{X, \sigma} \ge -X$; and the number $t_N$ of points of $A[N]$ on $E$ is $O(N^{2g - 2})$
([torsion points on the divisor](torsion-points-on-a-symmetric-theta-divisor.md)). Letting $N \to
\infty$ and then $\varepsilon \to 0$ gives $a \le \frac{1}{[k : \mathbb{Q}]} \sum_\sigma \int
f_{X, \sigma}$ for every $X$, and monotone convergence as $X \to \infty$ gives the bound
([the limit of the truncated integrals](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/le-average-integral-log-enorm-normalized.md)).
This proves the bound under that hypothesis.

## Depends on

- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md),
  for the period matrices $\tau_\sigma$

## Proof depends on

- [The Néron–Tate height and the normalized theta function at a point](neron-tate-height-and-normalized-theta-at-a-point.md)
  (Lemme 8.3)
- [Number of torsion points on a symmetric theta divisor](torsion-points-on-a-symmetric-theta-divisor.md),
  for $t_N = O(N^{2g - 2})$
- [The Néron–Tate height of an abelian variety over a number field](../../abelian-arithmetic-heights/neron-tate-height.md),
  which vanishes at the torsion points
- [The truncated logarithm of `|F_τ|` is a continuous function on the torus](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/exists-continuous-trunc-log-normalized-t.md),
  for $f_{X, \sigma}$
- [Riemann sums on the torus](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/integrals-of-periodic-functions/tendsto-riemann-sum.md)
- [Riemann sums on the torus, over the fundamental domain](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/integrals-of-periodic-functions/tendsto-riemann-sum-pi-ico.md)
- [The truncated theta integrals bound the integral of `log |F_τ|`](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/le-average-integral-log-enorm-normalized.md),
  for the limit $X \to \infty$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; arXiv:1105.1230 version 1, the
  version read, <https://arxiv.org/abs/1105.1230v1>: §8, Théorème 8.1, the function $F_\sigma$
  and the data $(H_\sigma, \chi_\sigma)$, p. 34, the choice of the symmetric representative and of
  the identification, p. 35, and the proof of Théorème 8.1, pp. 36–37; the height $h(A)$,
  Définition 2.1 and the relation $h_F(A) = h(A) - \frac{g}{2} \log \pi$, §2.3, pp. 6–7.
- P. Autissier, *Un lemme matriciel effectif*, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>; arXiv:1104.5644 version 1, the version read,
  <https://arxiv.org/abs/1104.5644v1>: Théorème 3.1 (Bost), p. 5, whose proof refers to the
  appendix of Gaudron and Rémond.
