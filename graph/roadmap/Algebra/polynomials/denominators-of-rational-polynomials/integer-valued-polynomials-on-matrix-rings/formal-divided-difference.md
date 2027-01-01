# Divided differences as formal polynomial quotients

Let $R$ be a commutative ring with identity and $g\in R[X]$. For each integer $k\ge 0$, the divided difference $\Phi^k g$ is a polynomial in $R[X_0,\ldots,X_k]$. Start with $\Phi^0 g(X_0)=g(X_0)$. For $k\ge 1$, write $\mathbf X=(X_0,\ldots,X_{k-2})$, the empty tuple when $k=1$, and set

$$
\Phi^k g(\mathbf X,X_{k-1},X_k)=
\frac{\Phi^{k-1}g(\mathbf X,X_{k-1})-\Phi^{k-1}g(\mathbf X,X_k)}{X_{k-1}-X_k}.
$$

The quotient is exact in the polynomial ring. For nodes $a_0,\ldots,a_k\in R$, possibly repeated, $\Phi^k g(a_0,\ldots,a_k)$ means the value of this polynomial after substituting $a_i$ for each $X_i$. The division takes place before substitution, not in $R$ at the chosen nodes.

## Depends on

- [Commutative ring with identity](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Multivariate polynomials over a commutative semiring](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

- [A linear factor of a polynomial minus its value](linear-factor-of-value-difference.md)
- [Uniqueness of quotient and remainder for a monic divisor](../../univariate-polynomial-arithmetic/monic-division-uniqueness.md)

## Related results

- [Divided differences](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/divided-differences.md)

## Sources

- Giulio Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://arxiv.org/pdf/1301.6332v3#page=6), Monatsh. Math. 173 (2014), 559–571, arXiv:1301.6332v3, §4, p. 6, choice of nodes in (6), recursive definition and polynomial specification immediately following (6).
- Mathlib, [Polynomial.X_sub_C_dvd_sub_C_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L633-L634 "Polynomial.X_sub_C_dvd_sub_C_eval"), for the linear factor of a polynomial minus its value.
