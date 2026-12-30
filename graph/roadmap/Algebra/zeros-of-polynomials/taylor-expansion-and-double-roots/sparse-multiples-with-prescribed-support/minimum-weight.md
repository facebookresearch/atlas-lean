# One monic multiple of minimum weight for each support

Let $K$ be a field of characteristic zero and let $1\le k\le n$ be integers. A monic polynomial has leading coefficient $1$. The **support** of a polynomial in $K[X]$ is the set of exponents with nonzero coefficient; its **weight** is the size of that set.

For each $k$-element set $J\subseteq\{0,\ldots,n-1\}$, there is exactly one monic polynomial of degree $n$ divisible by $(X+1)^k$ whose support is $J\cup\{n\}$. Thus exactly $\binom nk$ monic multiples of $(X+1)^k$ of degree $n$ have weight $k+1$, the minimum possible weight. The same conclusion holds over a field of prime characteristic $p$ when $n < p$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Monic polynomials of fixed degree](../../../polynomials/univariate-polynomial-arithmetic/monic-polynomials-of-fixed-degree/statement.md)
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**, for field characteristic.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)

## Proof depends on

- [Weight bound for a nonzero root of high multiplicity](weight-bound.md), for Brindza's lower bound $k+1$ in characteristic zero (Mattarei, v2, Lemma 1, p. 1) and its extension to degree below the characteristic (v2, p. 2).
- [Maximal minors of the binomial coefficient matrix for multiplication by $(X+1)^k$](maximal-minors-of-binomial-multiplication.md), for the determinant of Mattarei's square system (v2, equation (3), p. 4) (not read; unverified) in the lower coefficients of the monic quotient, with product coefficients zero outside $J\cup\{n\}$.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md), for the number of choices of $J$.

## Expansion

- The trivial kernel of the homogeneous system associated with equation (3).
- The unique monic quotient of degree $n-k$ whose product with $(X+1)^k$ has support exactly $J\cup\{n\}$.
- The count of monic multiples of minimum weight in characteristic zero and in characteristic greater than $n$ (Mattarei, Theorem 3 and the following paragraph, v2, p. 2).

## Related results

- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)
- [An injective coefficient map preserves multiplicity at each original point](https://github.com/facebookresearch/atlas-lean/blob/efa1f254a925b1cad7879535d386912b1060f7c8/graph/roadmap/Algebra/zeros-of-polynomials/root-multiplicities-under-coefficient-maps/multiplicity-under-an-injection.md)

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://doi.org/10.1142/S0219498807002338), *Journal of Algebra and Its Applications* 6 (2007), no. 3, 469–475. Read as [arXiv:math/0512239v2](https://arxiv.org/abs/math/0512239v2); locators are for that version: Theorem 3 and the following paragraph, p. 2; proof and characteristic restriction, pp. 4–5; Lemma 1, p. 1, as recalled from Brindza.
