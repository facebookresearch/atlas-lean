# Weighted polynomial substitution with distinct numerator degrees

Let $K$ be a field and let $x,y$ be indeterminates. Take nonzero coprime polynomials
$A,B\in K[x]$ of degrees $d$ and $e$, respectively, with $d>e>0$. Here coprimality means
that a polynomial linear combination of $A$ and $B$ equals $1$.

For a nonzero polynomial $P(y)=\sum_{i=0}^m p_i y^i\in K[y]$ of degree $m$, form the
element of the rational function field $K(x)$:

$$
H(x)=B(x)^m P\left(\frac{A(x)}{B(x)}\right).
$$

Then $H$ is a nonzero polynomial of degree $md$ and is coprime to $B$. In the expansion
of $H$, the terms $p_i A^i B^{m-i}$ with $p_i\ne 0$ have distinct degrees
$me+i(d-e)$. The fraction $H/B^m$ representing $P(A/B)$ is in lowest terms, so its
reduced denominator is $B^m$ up to a nonzero scalar. For $m=0$, the numerator is the
constant $p_0$ and the denominator is $1$.

## Expansion

Separate the calculation of the highest nonzero coefficient of $H$ from the question
of which factors of $B$ can divide $H$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Polynomial fractions with regular denominators](../rational-functions-over-a-commutative-ring/total-fractions.md)

## Proof depends on

- [Natural degree of a product](../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md)
- [Leading coefficient of a polynomial](../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/leading-coefficient-of-a-polynomial.md)
- [Bézout’s identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)
- [The reduced denominator divides the original denominator](../evaluating-rational-functions-at-a-point/reducing-a-denominator.md)

## Sources

The numerator and reduced denominator formulas are derived here.

- Mathlib, [RatFunc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Defs.lean#L66 "RatFunc") and [IsCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coprime/Basic.lean#L43 "IsCoprime"), for the definitions of rational functions and coprimality only.
