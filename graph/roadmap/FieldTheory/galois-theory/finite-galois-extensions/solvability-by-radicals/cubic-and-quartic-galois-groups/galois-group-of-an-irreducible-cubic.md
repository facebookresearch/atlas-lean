# Discriminant test for the Galois group of an irreducible cubic

Suppose $F$ is a field of characteristic different from two and $f\in F[X]$ is a separable irreducible cubic. Write $a$ for its leading coefficient and $r_1,r_2,r_3$ for its roots in a splitting field. The root discriminant is $D=\prod_{i<j}(r_i-r_j)^2$ (Conrad, Definition 1.2); the coefficient discriminant equals $a^4D$, so the two have the same square class. In the permutation action on its three roots, the Galois group is $A_3$ when $D$ is a square in $F$, and $S_3$ when it is not.

## Depends on

- [The discriminant of a cubic from its coefficients](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/cubic-coefficient-discriminant.md)
- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Separable extension](../../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- [Galois group of a polynomial](galois-group-of-a-polynomial.md)
- [Alternating group on a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)
- [Symmetric group: the group of permutations of a set](../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Proof depends on

- [The roots of an irreducible polynomial form one Galois orbit](transitivity-on-roots.md)
- [The discriminant detects even Galois permutations](the-alternating-fixed-field.md)
- [Transitive action](../../../../../GroupTheory/permutation-groups/group-actions/transitive-action.md)
- [Transitive subgroups of the symmetric group on three letters](transitive-subgroups-of-s3.md)

## Expansion


The [classification of transitive subgroups of the symmetric group on three letters](transitive-subgroups-of-s3.md) gives the two possible permutation groups in Conrad's proof of Theorem 2.1 (§2, p. 2). The proof invokes that classification without establishing it.

## Sources

- K. Conrad, [*Galois Groups of Cubics and Quartics (Not in Characteristic 2)*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf), PDF of 26 January 2025, Theorem 2.1 and proof, pp. 1–2, with Definition 1.2 on p. 1.
- Pinned Mathlib: [Cubic.discr_eq_prod_three_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CubicDiscriminant.lean#L467 "Cubic.discr_eq_prod_three_roots"), for the factor $a^4$ between the coefficient discriminant and the squared root-difference product.
