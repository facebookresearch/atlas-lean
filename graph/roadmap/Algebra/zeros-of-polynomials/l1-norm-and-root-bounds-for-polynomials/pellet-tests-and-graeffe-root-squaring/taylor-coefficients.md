# Taylor coefficients as values of Hasse derivatives

Let $R$ be a unital semiring, $p\in R[X]$, $a\in R$ and $k$ a nonnegative integer.
Write $T_a p=p(X+a)$ for the Taylor shift and $D_k p$ for the
[Hasse derivative of order $k$](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md)
of $p$. The coefficient of $X^k$ in the shift is

$$
[X^k](T_a p)=(D_k p)(a).
$$

Evaluation places coefficients to the left of powers of $a$. Multiplication in
$R$ need not commute, and the coefficient is zero outside the support of the shift.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.taylor_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L67 "Polynomial.taylor_coeff").
