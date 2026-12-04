# Strictness of the ordinary de Rham algebra

For a commutative ring B, the ordinary de Rham algebra over Z, with its literal exterior product and differential, is nonnegative and strictly graded commutative: x y=(−1)^(ij)y x for homogeneous degrees i,j, and x²=0 for every odd-degree x, including in characteristic2.

## Proof sketch

Use the native zero extension for negative degrees. Exterior generators anticommute and each degree-one generator squares to zero. Expand homogeneous elements into finite sums of products of generators: moving factors proves the graded sign rule; the square of each odd monomial has a repeated generator and vanishes, while mixed terms cancel in pairs without division by2. Transfer these identities through the specified literal product and complex comparison in the de Rham model.

## Depends on

- [Ordinary de Rham differential graded algebra](../../../../not-yet-classified/ordinary-de-rham-algebra-models/ordinary-de-rham-dg-algebra.md)
- [Strict nonnegative differential graded algebras](../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/differential-graded-algebras/strict-nonnegative-differential-graded-algebra.md)

## Proof depends on

- [Anticommutation of decomposable exterior products](../../../../../LinearAlgebra/multilinear-algebra/tensor-algebras/exterior-algebra/decomposable-exterior-products-anticommute.md)

## Sources

- Illusie, “Complexe de de Rham-Witt et cohomologie cristalline,” Annales scientifiques de l’É.N.S.12(1979),501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary0§3.1.1 and I.§1, especially Theorem1.3, Definitions1.4/1.12 and Proposition1.6.
- Atlas maintained native de Rham source at public b8fb963cde568fcf83ffb3550b6d49c6e354c15d — [source edition](https://github.com/facebookresearch/atlas-lean/blob/b8fb963cde568fcf83ffb3550b6d49c6e354c15d/MathlibExt/RingTheory/DeRhamSource/Complex.lean), deRhamComplex and its generator rule; Basic.lean deRhamDifferential_unique; Kaehler/DeRham.lean deRham_mul, degree preservation, scalar linearity and generator formula.
