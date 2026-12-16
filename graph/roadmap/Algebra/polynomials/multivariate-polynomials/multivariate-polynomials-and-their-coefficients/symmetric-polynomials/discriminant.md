# The discriminant as a symmetric function of the roots

Let $R$ be a commutative ring with identity contained in a commutative ring $B$. Suppose a
monic polynomial $P\in R[T]$ factors in $B[T]$ as $P(T)=\prod_{i=1}^n(T-\alpha_i)$.
Its discriminant is given by

$$
D(P)=\prod_{1\leq i<j\leq n}(\alpha_i-\alpha_j)^2.
$$

This is symmetric in the listed roots. Its value belongs to $R$, even though the individual
$\alpha_i$ are only assumed to belong to $B$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../rings-and-fields/subring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Symmetric group: the group of permutations of a set](../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Symmetry under permutation of variables](symmetric-polynomial.md)

## Proof depends on

- [The fundamental theorem of symmetric polynomials](fundamental-theorem.md)
- [Viète’s formulas for a product of linear factors](vieta.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 5, application of Theorem 5.36 after Remark 5.37(b), p. 79, including the displayed discriminant; see also the monic root formula in Chapter 4, p. 47.
