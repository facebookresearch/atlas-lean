# Newton coefficients on an ordered list with repetitions

Let $R$ be a commutative ring with identity, let $g\in R[X]$ have degree $m\ge0$, and choose $a_0,\ldots,a_m\in R$, not necessarily distinct. Then

$$g(X)=\sum_{k=0}^{m}\Phi^k g(a_0,\ldots,a_k)\prod_{j=0}^{k-1}(X-a_j).$$

The factor multiplying the order-zero divided difference is the empty product, equal to one. The polynomial divided differences make the same expansion meaningful when nodes repeat.

## Depends on

- [Polynomial divided differences at possibly repeated nodes](polynomial-differences.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Polynomial divided differences at possibly repeated nodes](polynomial-differences.md)
- [Successive Newton products form a polynomial basis](newton-product-basis.md)

## Expansion


The [basis of successive Newton products](newton-product-basis.md) makes the coefficients unique. It remains to show that the coefficient of the product of the first $k$ linear factors is the order-$k$ polynomial divided difference on $a_0,\ldots,a_k$, including when some of those nodes coincide.

## Related results

- [Newton form of the interpolating polynomial](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/newton-form-of-the-interpolating-polynomial.md)

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §4, pp. 564–565, Newton’s formula (6), recalled there.
