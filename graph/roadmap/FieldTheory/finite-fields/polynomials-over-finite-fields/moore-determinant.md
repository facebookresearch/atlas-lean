# Moore determinant

Let $q$ be a power of a prime number, let $A$ be a commutative algebra over the finite field $\mathbb F_q$, let $n \ge 1$, and let $x_1, \dots, x_n \in A$. Then

$$
\det\bigl(x_i^{q^{j-1}}\bigr)_{1 \le i, j \le n} = \prod_{a \in I} (a_1 x_1 + \dots + a_n x_n),
$$

where $I$ is the set of the vectors $a \in \mathbb F_q^n \setminus \{0\}$ whose last nonzero entry is $1$. With the vectors whose first nonzero entry is $1$, the product is $(-1)^{n(n-1)/2}$ times this determinant.

In particular, if $A$ is an integral domain, the determinant is $0$ if and only if $x_1, \dots, x_n$ are linearly dependent over $\mathbb F_q$.

## Depends on

- [The Galois field with pⁿ elements](../finite-field-existence.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Expansion of a determinant along a row](../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md)
- [Determinant after replacing a row by a linear combination](../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/determinant-after-a-row-combination.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [The Frobenius power endomorphism](../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Expansion

First check the statement against Theorem III of Moore's article cited below. A good expansion adds the polynomial $\prod_a (X - \sum_i a_i x_i)$ of a finite-dimensional $\mathbb F_q$-subspace of $A$ as a quotient of two such determinants.

## Sources

- E. H. Moore, *A two-fold generalization of Fermat's theorem*, Bulletin of the American Mathematical Society 2 (1896), 189–199, Section 3, Theorem III, p. 190, for the identity with the vectors whose last nonzero entry is $1$, and Theorem II, pp. 189–190, for $n = 1$ (not read; unverified).
- The sign for the other convention, the consequence for integral domains and the proof are derived here.
