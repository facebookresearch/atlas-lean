# Local norm quotient for evaluation of a theta section

Let $A$ be an abelian variety of dimension $g \ge 1$ over a number field $k$ and $L$ a symmetric
ample line bundle over $k$ representing a principal polarization. At each embedding of $k$ into
$\mathbb C$, fix an identification with a period torus for a reduced period matrix $\tau$ in
Siegel's fundamental domain. Require that the complex fibre of $L$ have the Appell–Humbert
form and semicharacter of $\tau$ under this identification.

Let $K/k$ be finite and $x \in A(K)$ outside the support of the effective divisor associated with
$L$. Over a finite extension $K'/K$ take a
[Moret-Bailly model](../../theta-height/moret-bailly-models/moret-bailly-model.md) with the marked
point $x$: the smooth group scheme $\mathcal A$ over $\mathcal O_{K'}$ and its cubist hermitian
line bundle $\overline{\mathcal L}$ have generic fibres identified with $A_{K'}$ and $L_{K'}$,
and the section $\epsilon_x$ lifts $x$. Write $\overline M = \epsilon_x^*\overline{\mathcal L}$
for the pullback. At finite places its norms come from this integral line; at infinity they are
induced by the cubist metric.

Put $H = H^0(A_{K'},L_{K'})$ and denote by $\overline H$ this space with the following adelic norms:

- At a finite place $v$, let $K'_v$ be the completion with valuation ring $\mathcal O_v$ and
  absolute value extending the usual one on the underlying rational completion. For nonzero
  $t \in H \otimes_{K'} K'_v$ use

    $$\lVert t\rVert_{\overline H,v} = \min\left\lbrace |c|_v : c \in (K'_v)^\times,\quad
      t/c \in H^0(\mathcal A,\mathcal L) \otimes_{\mathcal O_{K'}} \mathcal O_v \right\rbrace.$$

- At an archimedean place $v$ represented by $\sigma \colon K' \hookrightarrow \mathbb C$, use
  the model's $L^2$ norm on $H \otimes_\sigma \mathbb C$ for the cubist metric and Haar measure
  of mass one.

For nonzero $s \in H$ and a place $v$ of $K'$, the **local norm quotient** is

$$R_v(s,x) = \frac{\lVert s(x)\rVert_{\overline M,v}}{\lVert s\rVert_{\overline H,v}}.$$

## Depends on

- [Places of a number field](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)
- [Ring of integers](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Abelian varieties](../../abelian-schemes/abelian-scheme.md)
- [Line bundles](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ampleness](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Base change of an abelian variety](../../stable-faltings-height/field-base-change.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Symmetry of a line bundle](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Reduced period matrix](../autissier-matrix-lemma-proof/reduced-period-matrix-of-a-principal-polarization.md)
- [Siegel's fundamental domain](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/fundamental-domain.md)
- [Appell–Humbert data of a line bundle](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [The Appell–Humbert form of a period matrix](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form.md)
- [The semicharacter of a period matrix](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-char.md)
- [Moret-Bailly models](../../theta-height/moret-bailly-models/moret-bailly-model.md), including the cubist metric and the $L^2$ metric on the direct image
- [Hermitian vector bundles and pullback](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)

## Proof depends on

None.

## Sources

- É. Gaudron and G. Rémond, [*Théorème des périodes et degrés minimaux d'isogénies*](https://ems.press/journals/cmh/articles/12625),
  Comment. Math. Helv. 89 (2014), 343–403: §6.1, p. 368, formula (1) and the archimedean norm
  immediately following it ($n=1$) (not read; unverified); §8, pp. 395–397 (period data and symmetric representative) (not read; unverified),
  Lemme 8.3 and the beginning of its proof, p. 398 (model with a section, local quotient) (not read; unverified).
