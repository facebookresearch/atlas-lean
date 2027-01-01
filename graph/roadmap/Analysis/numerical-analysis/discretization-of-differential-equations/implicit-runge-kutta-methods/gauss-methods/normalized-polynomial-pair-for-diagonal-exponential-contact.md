# Normalized polynomial pair for diagonal exponential contact

Let $s\ge1$ be an integer, and let $P,Q$ be complex polynomials of degree at most $s$, with $Q(0)=1$. Suppose

$$P(z)/Q(z)-e^z=O(z^{2s+1})\qquad(z\to0).$$

Then the polynomials themselves are determined, not just their quotient:

$$P(z)=N_s(z),\qquad Q(z)=N_s(-z),\qquad N_j(z)=\sum_{k=0}^j\frac{(2j-k)!\,j!}{(2j)!\,k!\,(j-k)!}z^k.$$

In particular both degrees are exactly $s$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Eventual domination by one constant](../../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)
- [Diagonal Padé approximants of the exponential function](../../../../approximation-theory/diagonal-pade-approximants-of-the-exponential.md): notation for the explicit polynomials.

## Proof depends on

- [Diagonal Padé approximants of the exponential function](../../../../approximation-theory/diagonal-pade-approximants-of-the-exponential.md): the estimate following item 1 at indices $s$ and $s-1$, and the cross-multiplied identity of item 2 at $s$.
- [A common order bound survives addition](../../../../asymptotic-analysis/adding-big-o-estimates/a-common-order-bound-survives-addition.md)
- [A polynomial as a continuous function](../../../../../Topology/function-spaces/polynomial-functions-as-continuous-functions/a-polynomial-as-a-continuous-function.md)
- [Natural degree of a product](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md)
- [Degree bound for a difference of polynomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/degree-bound-for-a-difference-of-polynomials.md)
- [Leading coefficient of a polynomial](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/leading-coefficient-of-a-polynomial.md)

## Expansion

Compare the consecutive pairs at indices $s$ and $s-1$. Their cross difference has degree at most $2s-1$ and vanishes to at least this order at zero. Its leading coefficient is nonzero. Use the normalization at zero to rule out any different denominator of degree at most $s$.

## Sources

Derived here from the two contact estimates and the polynomial identity on the linked page about diagonal Padé approximants.
