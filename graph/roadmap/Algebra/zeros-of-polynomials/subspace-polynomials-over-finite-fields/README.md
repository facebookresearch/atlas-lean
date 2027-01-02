# Subspace polynomials over finite fields

Fix a prime power $q$ and $2<k<n$. For a $k$-dimensional subspace of $\mathbb F_{q^n}$ over $\mathbb F_q$, multiplying the linear factors at all its vectors gives a monic polynomial with only powers $X^{q^j}$. Its roots recover the subspace without multiplicities. A general nonzero linearized polynomial need not have simple roots. Keeping track of the ordinary multiplicity, the field of splitting, and the two highest nonzero exponent indices distinguishes these cases.

## A polynomial for a root subspace

- [A subspace polynomial relative to a finite field](subspace-polynomial.md)
- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)
- [The monic polynomial attached to a finite-field subspace](root-product.md)

## Roots with multiplicity

- [Root multiplicity of a polynomial](root-multiplicity.md)
- [Multiplicity at zero and the least exponent](multiplicity-at-zero.md)
- [An injective coefficient map preserves root multiplicity](multiplicity-under-embedding.md)
- [When zero is a simple root of a linearized polynomial](simple-zero.md)
- [All roots of a nonzero linearized polynomial have the same multiplicity](root-space-and-multiplicity.md)
- [The coefficient of the linear term tests simplicity](linear-coefficient-criterion.md)
- [Factoring off the common multiplicity of a linearized polynomial](common-frobenius-power.md)

## Information in the coefficients

- [The gap between the two highest nonzero Frobenius exponents](coefficient-gap.md)
- [Multiplication by a nonzero field element on a subspace](scalar-bijection.md)
- [Extracting a common scalar from the root factors](scalar-factors.md)
- [The root polynomial of a scaled subspace](scaling.md)
- [Frobenius shifts conjugate the coefficients of the root polynomial](frobenius-shift.md)

## Polynomial tools for intersections

- [Roots of the Euclidean gcd of two polynomials](common-roots-of-the-euclidean-gcd.md)
- [Squarefree divisors of positive powers](squarefree-divisors-of-powers.md)
- [Uniform degree bound for a finite sum of polynomials](natural-degree-of-a-finite-sum.md)
- [Degree bound for a difference of polynomials](natural-degree-of-a-difference.md)

## Intersections of distinct subspaces

- [Coefficients bound the intersection of two distinct root spaces](intersection-dimension-from-exponent-indices.md)

## Related results

- [Testing divisibility by a split polynomial with root multiplicities](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/divisibility.md)

For coefficients in the prime field and prime-power exponents with base $p$, see [Additive polynomials over $\mathbb{F}_p$](../../../Logic/model-theory/part-01/diophantine-definability-with-additive-polynomia/additive-polynomials.md). The wider coefficient field and the choice of $q$ are part of the setting here. Compare [A reduced polynomial vanishing on the whole field grid is zero](https://github.com/facebookresearch/atlas-lean/blob/6d0e3ebb925930101b05a8e2d927c6bbf73aa67d/graph/roadmap/FieldTheory/finite-fields/permutation-polynomials/polynomial-functions-over-finite-fields/vanishing-test.md), [The cardinal-power endomorphism of a finite-field algebra](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/frobenius-over-the-base-field.md), and [Frobenius on polynomial coefficients and exponents](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/polynomial-coefficients.md).
- [Subfield linearity forces a coefficient gap of at least the subfield degree](subfield-linearity-gap.md)
- [Coefficient gaps bound intersections of subspaces of unequal dimensions](unequal-dimension-gap-bound.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), arXiv:1404.7739v3, §II, standing convention, p. 2; Definitions 1–3, Theorem 1 and Lemmas 1–6, pp. 3–5; specialization of Lemma 4 to distinct subspaces of equal dimension, p. 4.
- Journal edition: [*IEEE Transactions on Information Theory* **62** (2016), no. 3, 1157–1165](https://doi.org/10.1109/TIT.2016.2520479) (not read; unverified).
