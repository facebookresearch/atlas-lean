# Exact first-order evaluation at a square-zero increment

Let $R$ be a commutative semiring with identity and $S$ a commutative ring with identity equipped with an $R$-algebra structure. For $P\in R[T]$, let $P'$ be its formal derivative. When evaluating either polynomial in $S$, send its coefficients through the given map $R\to S$.

If $x,h\in S$ and $h^2=0$, then the following is an equality in $S$:

$$P(x+h)=P(x)+P'(x)h.$$

The square-zero condition is on the increment $h$, not on $x$ or $P(x)$. The coefficient semiring need not have additive inverses, and there is no division by a factorial.

## Related results

- [First-order Taylor expansion of a polynomial](../../../../zeros-of-polynomials/taylor-expansion-and-double-roots/exists-unique-taylor-remainder.md), for the polynomial identity with a quadratic remainder over a commutative ring.
- [Comparing repeated ordinary differentiation with a Hasse derivative](../iterated-ordinary-derivative.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.aeval_add_of_sq_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L187 "Polynomial.aeval_add_of_sq_eq_zero").
