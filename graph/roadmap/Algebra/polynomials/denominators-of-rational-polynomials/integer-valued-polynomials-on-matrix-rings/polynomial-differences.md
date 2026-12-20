# Polynomial divided differences at possibly repeated nodes

Let $R$ be a commutative ring with identity and $g\in R[X]$. Its order-zero divided difference is $\Phi^0g(X_0)=g(X_0)$. For $k\ge1$, keep the first $k-1$ variables fixed and form

$$\Phi^k g(X_0,\ldots,X_k)=\frac{\Phi^{k-1}g(X_0,\ldots,X_{k-2},X_{k-1})-\Phi^{k-1}g(X_0,\ldots,X_{k-2},X_k)}{X_{k-1}-X_k}.$$

The prefix is empty for $k=1$. This is an exact polynomial quotient in indeterminates and defines a symmetric polynomial over $R$. To evaluate at nodes that coincide, evaluate this polynomial; do not divide by the difference of the node values.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

Construct the polynomial quotient before specializing its variables, as in Peruginelli, §4 immediately after (6), p. 565.

## Related results

- [Divided differences](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/divided-differences.md)

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §4, pp. 564–565, definition following Newton’s formula (6) and the symmetry statement.
