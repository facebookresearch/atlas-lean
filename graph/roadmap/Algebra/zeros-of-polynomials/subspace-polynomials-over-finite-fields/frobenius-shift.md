# Frobenius shifts conjugate the coefficients of the root polynomial

Let $q$ be a prime power, let $2<k<n$, and let $V$ be a $k$-dimensional $\mathbb F_q$-subspace of $F=\mathbb F_{q^n}$. Fix $s\in\{0,\ldots,n-1\}$ and let $V^{(s)}=\{v^{q^s}:v\in V\}$. If $P_V(X)=X^{q^k}+\sum_{j=0}^{k-1} a_j X^{q^j}$, then

$$P_{V^{(s)}}(X)=X^{q^k}+\sum_{j=0}^{k-1}a_j^{q^s}X^{q^j}.$$

The variable exponents are unchanged. It is the elements of $V$ and the coefficients of its polynomial that undergo the field automorphism.

## Depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Submodule](../../modules/submodule.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md)

## Expansion

The coefficient automorphism carries each root to its Frobenius image and preserves the number of distinct roots. The monic polynomial of the same degree with that root set is unique.

## Related results

- [The cardinal-power endomorphism of a finite-field algebra](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/frobenius-over-the-base-field.md)
- [Frobenius on polynomial coefficients and exponents](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/polynomial-coefficients.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, introduction of the Frobenius shift and Lemma 6 with its proof, p. 5.
