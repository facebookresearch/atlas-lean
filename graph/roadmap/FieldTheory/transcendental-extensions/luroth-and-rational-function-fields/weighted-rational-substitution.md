# When a weighted rational substitution gives a polynomial

Let $K$ be a field and let $A,B\in K[x]$ be nonzero coprime polynomials of degrees $d$ and $e$, respectively, with $d>e>0$. Let $n$ be a nonnegative integer and $r\in K(y)$ a nonzero rational function. Substitution is in the rational function field $K(x)$.

Then

$$
B(x)^n r\left(\frac{A(x)}{B(x)}\right)\in K[x]
\quad\Longleftrightarrow\quad
r\in K[y]\ \text{and}\ \deg r\le n.
$$

When these conditions hold, the polynomial on the left has degree $ne+(d-e)\deg r$. For $n=0$ the criterion allows precisely the nonzero constants.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Polynomial fractions with regular denominators](../rational-functions-over-a-commutative-ring/total-fractions.md)
- [Nonconstant rational functions are transcendental over the constants](nonconstant-transcendental.md)

## Proof depends on

- [The normalized numerator and denominator are coprime](../evaluating-rational-functions-at-a-point/coprime-representatives.md)
- [Every field has an algebraic closure](../../extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Natural degree of a product](../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md)

## Expansion

- Existence, for each finite pole $z$ of $r$ over an algebraic closure, of a point $t$ with $B(t)\ne 0$ and $A(t)/B(t)=z$.
- The reduced denominator of $r(A/B)$ for polynomial $r$.
- The degree of the numerator of that reduced fraction.

## Sources

- Mathlib, [RatFunc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Defs.lean#L66 "RatFunc") and [IsCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coprime/Basic.lean#L43 "IsCoprime"), for the definitions of rational functions and coprimality only. The criterion and degree formula are derived here.
