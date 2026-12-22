# Normal subgroups and Galois fixed fields

Let $E/F$ be finite Galois, let $G=\operatorname{Gal}(E/F)$, and let $H\leq G$. The field $E^H$ fixed by $H$ is normal over $F$ if and only if $H$ is normal in $G$. In that case $E^H/F$ is Galois, and restriction of automorphisms induces the isomorphism

$$
G/H\longrightarrow\operatorname{Gal}(E^H/F),\qquad \sigma H\longmapsto\sigma|_{E^H}.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Four equivalent characterizations of finite Galois extensions](../galois-extension-characterization.md)
- [Normal field extension](normal-field-extension.md)
- [Fixed subfield of a monoid action](fixed-field-of-automorphisms.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [The order-reversing Galois correspondence](finite-galois-correspondence.md)
- [Conjugate Subgroups](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/conjugate-subgroups.md)
- [Artin's degree formula for a fixed field](artin-fixed-field-degree.md)
- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)
- [Four equivalent characterizations of finite Galois extensions](../galois-extension-characterization.md)
- [Separable extension](../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Remarks

Mathlib provides the [normality criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Infinite.lean#L257 "InfiniteGalois.normal_iff_isGalois") for the subgroup fixing an intermediate field of a Galois extension, even an infinite one. For a finite Galois extension and a normal subgroup, it constructs the [isomorphism induced by restriction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Basic.lean#L456 "IsGalois.normalAutEquivQuotient").

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, Theorem 3.17(d), p. 39; proof on p. 40.
- Keith Conrad, [*The Galois Correspondence*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoiscorr.pdf), Theorem 5.6(c), p. 18, for the restriction map.
