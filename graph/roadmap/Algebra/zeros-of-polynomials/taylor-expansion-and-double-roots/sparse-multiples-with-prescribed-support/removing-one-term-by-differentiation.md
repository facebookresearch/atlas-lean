# Removing one term of a polynomial by differentiation

Let $K$ be a field and $f\in K[X]$ a nonzero polynomial. Suppose that $K$ has characteristic zero or has prime characteristic $p$ with $\deg f<p$. The weight of a polynomial is the number of exponents with nonzero coefficient. Let $m$ be the least exponent with nonzero coefficient in $f$, and write $f=X^mg$, so that $g(0)\ne0$.

1. The formal derivative $g'$ has weight one less than $f$. In particular $g'=0$ if and only if $f$ has weight $1$.
2. Let $a\in K$ be nonzero and $k\ge1$. If $(X-a)^k$ divides $f$, then $(X-a)^{k-1}$ divides $g'$.

The hypothesis on the characteristic cannot be dropped in item 1: in prime characteristic $p$ it fails for a polynomial of degree $p$ and weight $2$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**, for field characteristic

## Proof depends on

- [Coefficients of the formal derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md), for item 1
- [The product rule for Hasse differentiation](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/product-rule.md), in order one, for item 2
- Powers of coprime polynomials are coprime, and a polynomial that is coprime to one factor of a product and divides the product divides the other factor (`IsCoprime.pow` and `IsCoprime.dvd_of_dvd_mul_left` in Mathlib), for $X^m$ and $(X-a)^k$ in item 2

## Expansion

Compare the step with the proof of Lemma 1 in the article cited below, which recalls the bound from Brindza.

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://doi.org/10.1142/S0219498807002338), *Journal of Algebra and Its Applications* 6 (2007), no. 3, 469–475; in [arXiv:math/0512239v2](https://arxiv.org/abs/math/0512239v2), Lemma 1, p. 1, and the paragraph after Theorem 3, p. 2: background, for the weight bound to which the step leads.
- The statement and its proof are derived here.
