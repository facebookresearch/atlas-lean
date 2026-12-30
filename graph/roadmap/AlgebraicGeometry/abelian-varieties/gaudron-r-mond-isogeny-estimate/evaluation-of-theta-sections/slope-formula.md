# Slope formula for evaluation of a theta section

Take the fields $k \subseteq K \subseteq K'$, principally polarized abelian variety $A$, fixed
symmetric representative $L$, period identifications, point $x$ off the associated divisor and
Moret-Bailly model of the [local norm quotient](local-norm-quotient.md). Write $\overline H$ for
the metrized space of sections $H = H^0(A_{K'},L_{K'})$ and $\overline M$ for the metrized line
$\epsilon_x^*\overline{\mathcal L}$ at $x$.

Let $\hat\mu$ denote normalized Arakelov slope. On a line it is the negative of the height of any
nonzero vector, with vector height the sum of the logarithms of its local norms weighted by
$[K'_v : \mathbb Q_v]/[K' : \mathbb Q]$. Here $\mathbb Q_v$ denotes the completion at the place
below $v$.

## Depends on

- [Places of a number field](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)
- [Local norm quotient for evaluation of a theta section](local-norm-quotient.md)
- [Reduced period matrix](../autissier-matrix-lemma-proof/reduced-period-matrix-of-a-principal-polarization.md)
- [Appell–Humbert data of a line bundle](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [Abelian varieties](../../abelian-schemes/abelian-scheme.md)
- [Base change of an abelian variety](../../stable-faltings-height/field-base-change.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Symmetry of a line bundle](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Moret-Bailly models](../../theta-height/moret-bailly-models/moret-bailly-model.md)
- [Hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)
- [Arithmetic degree](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)

## Proof depends on

- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), item 3, for the dimension of $H$

## Expansion

A good expansion states, with a source usable on its own or a Lean proof, the relation between
$\hat\mu(\overline H)$, $\hat\mu(\overline M)$ and the local norm quotients $R_v(s,x)$ over all
places $v$ of $K'$, for a nonzero $s \in H$. Gaudron and Rémond give it in the first display of the
proof of Lemme 8.3, p. 398 (not read; unverified).

## Sources

- É. Gaudron and G. Rémond, [*Théorème des périodes et degrés minimaux d'isogénies*](https://ems.press/journals/cmh/articles/12625),
  Comment. Math. Helv. 89 (2014), 343–403: §6.5, p. 373 (vector height) (not read; unverified), §6.8, p. 377
  (slope of a line, before (12)) (not read; unverified), and §8, pp. 395–398 (not read; unverified), especially the first display in the
  proof of Lemme 8.3, p. 398 (nonvanishing and slope identity) (not read; unverified).
