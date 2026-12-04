# Ordinary de Rham differential graded algebra

For commutative rings $R,B$ and an $R$-algebra $B$, construct a differential graded $R$-algebra whose cochain complex is the ordinary de Rham complex of $B/R$, with zero negative degrees. Its homogeneous product is exterior wedge and its degree-zero unit is the scalar map $R\to B$. The identity comparison of the underlying complex respects these products and units.

## Construction

Define the product cochain map on each tensor summand of degrees i,j by exterior wedge, using zero maps in negative degrees. After the actual differential comparison, the R-linearity and graded Leibniz laws give the chain-map equation for the tensor differential with its Koszul sign. Define the unit from R[0]; base-scalar derivatives vanish. Check associativity and unit diagrams on homogeneous tensor summands by the exterior algebra laws. For the commutativity field, the cochain braiding sends alpha tensor beta in degrees i,j to (−1)^(ij) beta tensor alpha. Exterior graded commutativity gives beta wedge alpha=(−1)^(ij) alpha wedge beta, so multiplication after braiding is (−1)^(2ij) alpha wedge beta=alpha wedge beta. Verify this first on decomposable exterior generators using the native anticommutation lemma, then extend by bilinearity and their spanning. Negative summands are zero. These checks give the exact complex, product, scalar-unit and braided-commutativity fields of DeRhamAlgebraModel.

## Sources

- Atlas maintained native de Rham source at public b8fb963cde568fcf83ffb3550b6d49c6e354c15d — [source edition](https://github.com/facebookresearch/atlas-lean/blob/b8fb963cde568fcf83ffb3550b6d49c6e354c15d/MathlibExt/RingTheory/DeRhamSource/Complex.lean), deRhamComplex and its generator rule; Basic.lean deRhamDifferential_unique; Kaehler/DeRham.lean deRham_mul, degree preservation, scalar linearity and generator formula.
- Illusie, “Complexe de de Rham-Witt et cohomologie cristalline,” Annales scientifiques de l’É.N.S.12(1979),501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary0§3.1.1 and I.§1, especially Theorem1.3, Definitions1.4/1.12 and Proposition1.6.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorAlgebra/Basic.lean), ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm408–415; extension from exterior generators by bilinearity.

## Expansion

Complete the cochain tensor-product, unit, differential and braided-commutativity assembly for the specified ordinary de Rham model. The fixed relative differential, wedge and scalar-unit comparisons must be verified for every pair of commutative coefficient rings. The source construction below remains separate from the implementation of that complete model.

- [De Rham Complex](../../../RingTheory/not-yet-classified/complex/de-rham-complex.md)
- [De Rham Algebra Model](../../../RingTheory/not-yet-classified/ordinary-de-rham-algebra-models/de-rham-algebra-model.md)
- [Wedge](../../../RingTheory/not-yet-classified/ordinary-de-rham-algebra-models/wedge.md)
- [The two de Rham differential constructions agree](../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/native-de-rham-differential-comparison.md)
- [Consecutive de Rham differentials compose to zero](../../../RingTheory/not-yet-classified/basic/de-rham-differential-comp-de-rham-differ.md)
- [De Rham algebra Map smul](../../../RingTheory/not-yet-classified/de-rham/de-rham-algebra-map-smul.md)
- [De Rham mul](../../../RingTheory/not-yet-classified/de-rham/de-rham-mul.md)
- [Anticommutation of decomposable exterior products](../../../LinearAlgebra/multilinear-algebra/tensor-algebras/exterior-algebra/decomposable-exterior-products-anticommute.md)
