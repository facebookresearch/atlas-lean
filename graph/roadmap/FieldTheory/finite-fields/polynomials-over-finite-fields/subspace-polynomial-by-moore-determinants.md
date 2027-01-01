# The polynomial of a finite subspace as a quotient of Moore determinants

Let $q$ be a prime power and $A$ a commutative algebra with identity
over $\mathbb F_q$. Let $x_1,\ldots,x_n$ be an ordered $\mathbb F_q$-basis
of a subspace $V\subseteq A$ of finite dimension $n\ge0$: every vector
of $V$ has a unique expression $\sum_i a_i x_i$ with $a_i\in\mathbb F_q$.
For any list
of length $m$ write

$$
D(y_1,\ldots,y_m)=\det(y_i^{q^{j-1}})_{1\le i,j\le m},\qquad D()=1.
$$

View $x_1,\ldots,x_n$ as constant polynomials when appending the
indeterminate $X$ as the **last** entry. In $A[X]$ one has

$$
D(x_1,\ldots,x_n,X)=D(x_1,\ldots,x_n)\prod_{v\in V}(X-v).
$$

If $D(x_1,\ldots,x_n)$ is nonzero and not a zero divisor, then the
polynomial $\prod_{v\in V}(X-v)$ is the unique exact quotient of the
left side by this constant in $A[X]$. In particular this applies when
$A$ is an integral domain. The identity without division also holds
when the determinant is a zero divisor. For $n=0$ the subspace is
$\{0\}$ and the quotient is $X$.

## Depends on

- [The Galois field with a prime power number of elements](../finite-field-existence.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Moore determinant](moore-determinant.md), for the product identity and the nonvanishing criterion over a domain.
- [Expansion along a row](../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md), for the leading coefficient in the universal polynomial identity.
- [The Frobenius power endomorphism](../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md), iterated from the characteristic prime to $q$.
- [Polynomial evaluation commutes with the Frobenius power](aeval-pow-card-eq-pow-card.md), applied to constants in $\mathbb F_q$.
- [Root bound over an integral domain](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Determinant after replacing a row by a linear combination](../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/determinant-after-a-row-combination.md), with coefficient zero on the last row, for the vanishing at each sum.
- [Products of nonzero multivariate polynomials over a semiring without zero divisors](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/no-zero-divisors-in-polynomial-rings.md), so that the polynomial ring in $T_1,\ldots,T_n$ over $\mathbb F_q$ is an integral domain.
- [Cancellation by a nonzero element that is not a zero divisor](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/cancel-a-non-zero-divisor.md), applied coefficientwise.

## Related results

- [The monic polynomial attached to a finite-field subspace](../../../Algebra/zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-product.md), for subspaces of a finite extension field.

## Expansion

Separate the parts of the normalized product with last coordinate zero
and one, keeping the identity in the polynomial ring before cancelling.

## Sources

The quotient formula is derived here from the last-entry normalization
of the Moore determinant.
