# Recovering the monic gcd from trailing-column relations

Let $P,Q_1,\ldots,Q_r\in K[t]$ over a field of characteristic zero, with $r\geq1$, $\deg P=n\geq1$ and $\deg Q_j\le n$. Form the vertically stacked Bézout matrix with columns $c_1,\ldots,c_n$ in the monomial basis $1,t,\ldots,t^{n-1}$. Suppose its rank is $n-k$ with $0\le k<n$. In the relations

$$c_i=\sum_{j=k+1}^n h_{ji}c_j\qquad(1\le i\le k),$$

use the coefficients of $c_{k+1}$ to form the polynomial

$$t^k+\sum_{i=1}^k h_{k+1,i}\,t^{i-1}.$$

This polynomial is the monic greatest common divisor of $P,Q_1,\ldots,Q_r$; when $k=0$, the sum is empty and the polynomial is $1$.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [The rank of stacked Bézout matrices gives the degree of a polynomial gcd](stacked-rank.md)
- [The trailing monomial-basis columns span the stacked Bézout matrix](trailing-columns.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [The trailing monomial-basis columns span the stacked Bézout matrix](trailing-columns.md)
- [The rank of stacked Bézout matrices gives the degree of a polynomial gcd](stacked-rank.md)

## Expansion

The proof needs the identification of the first trailing-column coefficients with the gcd coefficients, referenced in §4.1, and monic normalization over a field.

## Related results

- [The greatest common divisor generates the two-element ideal](https://github.com/facebookresearch/atlas-lean/blob/20f373916e0378ad8db601b57425a53a35a9d3bc/graph/roadmap/RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §4.1, Theorem 4, pp. 7–8, and its monic normalization on p. 8. The formula uses the first of the trailing columns.
