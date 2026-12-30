# Evaluation of a theta section at a finite place

Use the hypotheses and notation of the [local norm quotient](local-norm-quotient.md), including
the fixed symmetric representative $L$ of the principal polarization on $A$, the point $x$ off
its divisor and the Moret-Bailly model $(\mathcal A,\overline{\mathcal L},\epsilon_x)$ over
$\mathcal O_{K'}$. Let $s$ be any nonzero element of $H = H^0(A_{K'},L_{K'})$.

For every finite place $v$ of $K'$, let $\mathcal O_v$ be the valuation ring of $K'_v$ and
choose a basis element $s_v$ of the free rank-one $\mathcal O_v$-module

$$H^0(\mathcal A,\mathcal L) \otimes_{\mathcal O_{K'}} \mathcal O_v.$$

## Depends on

- [Finite places](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/finite-place.md)
- [Ring of integers](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Local norm quotient for evaluation of a theta section](local-norm-quotient.md)
- [Reduced period matrix](../autissier-matrix-lemma-proof/reduced-period-matrix-of-a-principal-polarization.md)
- [Appell–Humbert data of a line bundle](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [Abelian varieties](../../abelian-schemes/abelian-scheme.md)
- [Base change of an abelian variety](../../stable-faltings-height/field-base-change.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Symmetry of a line bundle](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Moret-Bailly models](../../theta-height/moret-bailly-models/moret-bailly-model.md)
- [Hermitian vector bundles and pullback](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)

## Proof depends on

- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), items 2–3, for the rank of the section module

## Expansion

A good expansion states the value of $R_v(s,x)$ at a finite place $v$, with a source usable on its
own or a Lean proof. Gaudron and Rémond treat the ultrametric case in the proof of Lemme 8.3, p. 398
(not read; unverified).

## Sources

- É. Gaudron and G. Rémond, [*Théorème des périodes et degrés minimaux d'isogénies*](https://ems.press/journals/cmh/articles/12625),
  Comment. Math. Helv. 89 (2014), 343–403: §6.1, formula (1), p. 368 (not read; unverified), and §8, pp. 395–398 (not read; unverified),
  especially the ultrametric case in the proof of Lemme 8.3, p. 398 (not read; unverified).
