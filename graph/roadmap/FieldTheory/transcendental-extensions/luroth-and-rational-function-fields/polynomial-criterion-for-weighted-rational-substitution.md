# Polynomial criterion for weighted rational substitution

Let $K$ be a field, let $x,y$ be indeterminates, and take nonzero coprime polynomials
$A,B\in K[x]$. Write $d=\deg A$ and $e=\deg B$ and assume $d>e>0$. Coprimality means
there are $U,V\in K[x]$ with $UA+VB=1$.

Let $n$ be a nonnegative integer and let $r\in K(y)$ be nonzero. Substitute $A/B$ for
$y$ in the rational function field $K(x)$, not pointwise on $K$. Then

$$
B(x)^n r\left(\frac{A(x)}{B(x)}\right)\in K[x]
\quad\Longleftrightarrow\quad
r\in K[y]\ \text{and}\ \deg r\le n.
$$

Whenever these conditions hold, the polynomial on the left is nonzero and has degree
$ne+(d-e)\deg r$, where $\deg r$ is the degree of $r$ as a polynomial in $y$.
In particular, for $n=0$ precisely the nonzero constants qualify.

## Expansion

Distinguish a pole of $r$ at a finite point over an algebraic closure from a power of $B$
left in the denominator after substituting into a polynomial. The two obstructions concern
different denominators.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Polynomial fractions with regular denominators](../rational-functions-over-a-commutative-ring/total-fractions.md)
- [Nonconstant rational functions are transcendental over the constants](nonconstant-transcendental.md)

## Proof depends on

- [Weighted polynomial substitution with distinct numerator degrees](weighted-polynomial-substitution-with-distinct-numerator-degrees.md)
- [The normalized numerator and denominator are coprime](../evaluating-rational-functions-at-a-point/coprime-representatives.md)
- [Every field has an algebraic closure](../../extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Four criteria for an algebraically closed field](../../extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/criteria-for-an-algebraically-closed-field.md)
- [Natural degree of a product](../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md)

## Sources

The criterion and degree formula are derived here.

- Mathlib, [RatFunc](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Defs.lean#L66 "RatFunc") and [IsCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coprime/Basic.lean#L43 "IsCoprime"), for the definitions of rational functions and coprimality only.
