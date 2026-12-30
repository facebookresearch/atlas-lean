# The Néron–Tate height and the normalized theta function at a point

Let $A$ be an abelian variety of dimension $g \ge 1$ over a number field $k$. Fix a symmetric
ample line bundle $L$ over $k$ representing a principal polarization, and let $E$ be its
associated effective divisor.

For every embedding $\sigma \colon k \hookrightarrow \mathbb C$, fix a reduced period matrix
$\tau_\sigma$ in Siegel's fundamental domain and an isomorphism of complex abelian varieties

$$A_\sigma(\mathbb C) \simeq \mathbb C^g / (\mathbb Z^g + \tau_\sigma \mathbb Z^g).$$

Assume that each identification takes the **fixed representative** $L_\sigma$ to the line bundle
with the [Appell–Humbert form](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form.md)
$H_\sigma$ and [semicharacter](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-char.md)
$\chi_\sigma$ of $\tau_\sigma$. Write $F_\sigma$ for the
[normalized theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/normalized-theta.md)
$F_{\tau_\sigma}$. With $h_F$ the stable Faltings height in Faltings' normalization, set

$$h(A) = h_F(A) + \frac{g}{2}\log\pi, \qquad
  a = -\frac12\left(h(A) + \frac{g}{2}\log(2\pi)\right).$$

Let $K/k$ be finite and $x \in A(K)$ outside the support of $E$. Write $\hat h_L(x)$ for the
Néron–Tate height relative to $L$, with the
[normalization on Moret-Bailly models](../../theta-height/moret-bailly-models/neron-tate-heights-on-moret-bailly-models.md).
For each $\sigma \colon K \hookrightarrow \mathbb C$, use the data for $\sigma|_k$ and choose any
$z_\sigma \in \mathbb C^g$ with $\exp_{A_\sigma}(z_\sigma) = x_\sigma$, the image of $x$ under
$\sigma$. Then

$$a \le \hat h_L(x) + \frac{1}{[K : \mathbb Q]}
  \sum_{\sigma \colon K \hookrightarrow \mathbb C} \log |F_\sigma(z_\sigma)|.$$

## Depends on

- [Abelian varieties](../../abelian-schemes/abelian-scheme.md)
- [Commutative abelian schemes](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
- [Base change of an abelian variety](../../stable-faltings-height/field-base-change.md)
- [Line bundles](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ampleness](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Symmetry of a line bundle](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [The exponential and the lattice of periods](exponential-and-lattice-of-periods.md)
- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md)
- [Siegel's fundamental domain](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/fundamental-domain.md)
- [Appell–Humbert data of a line bundle](riemann-form-of-an-invertible-sheaf.md)
- [The form $H_\sigma$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form.md)
- [The semicharacter $\chi_\sigma$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-char.md)
- [The normalized theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/normalized-theta.md)
- [Stable Faltings height](../../stable-faltings-height/faltings-height.md)
- [Néron–Tate height for a symmetric projective embedding](../../abelian-arithmetic-heights/neron-tate-height.md), for the projective convention only

## Proof depends on

- [Moret-Bailly models](../../theta-height/moret-bailly-models/moret-bailly-model.md)
- [Existence of Moret-Bailly models](../../theta-height/moret-bailly-models/existence-of-moret-bailly-models.md), with the marked point $x$
- [Local norm quotient for evaluation of a theta section](../evaluation-of-theta-sections/local-norm-quotient.md)
- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), items 2–3, for the rank of the space of sections
- [Slope formula for evaluation of a theta section](../evaluation-of-theta-sections/slope-formula.md)
- [Arakelov slope of a Moret-Bailly model](../../theta-height/moret-bailly-models/arakelov-slope-of-moret-bailly-models.md), for the slope $a$ of the section line
- [Invariance of the stable Faltings height under finite extension](../../stable-faltings-height/faltings-height-field-base-change.md)
- [Néron–Tate heights on Moret-Bailly models](../../theta-height/moret-bailly-models/neron-tate-heights-on-moret-bailly-models.md), for the slope of the line at $x$
- [Evaluation at a finite place](../evaluation-of-theta-sections/finite-evaluation.md)
- [Evaluation at an archimedean place](../evaluation-of-theta-sections/archimedean-evaluation.md)
- [Periodicity of the absolute value of the normalized theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/norm-normalized-theta-add-lattice.md)

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; arXiv:1105.1230 version 1, the
  version read, <https://arxiv.org/abs/1105.1230v1>: §8, the function $F_\sigma$, the data
  $(H_\sigma, \chi_\sigma)$ and Lemme 8.2, p. 34; the choice of the symmetric representative and of
  the identification, with $L_\sigma$ corresponding to the sheaf of data $(H_\sigma, \chi_\sigma)$,
  and Lemme 8.3, p. 35, with its proof, p. 36; §6.1, the Moret-Bailly model, the adelic hermitian
  bundles $\overline{H}_n$ and the relations (1)–(3), pp. 16–17; the height $h(A)$, Définition 2.1
  and the relation $h_F(A) = h(A) - \frac{g}{2} \log \pi$, §2.3, pp. 6–7.
