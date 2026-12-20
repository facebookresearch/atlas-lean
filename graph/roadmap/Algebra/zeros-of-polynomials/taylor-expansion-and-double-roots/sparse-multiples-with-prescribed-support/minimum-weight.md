# One monic multiple of minimum weight for each support

Let $K$ be a field of characteristic zero and let $1\le k\le n$ be integers. A monic polynomial has leading coefficient $1$. The **support** of a polynomial in $K[X]$ is the set of exponents with nonzero coefficient; its **weight** is the size of that set.

For each $k$-element set $J\subseteq\{0,\ldots,n-1\}$, there is exactly one monic polynomial of degree $n$ divisible by $(X+1)^k$ whose support is $J\cup\{n\}$. Thus exactly $\binom nk$ monic multiples of $(X+1)^k$ of degree $n$ have weight $k+1$, the minimum possible weight. The same conclusion holds over a field of prime characteristic $p$ when $n<p$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**, for field characteristic.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)

## Proof depends on

- Mattarei uses the bound of Brindza, as recalled in Lemma 1 (v2, p. 1): in characteristic zero a nonzero root of multiplicity at least $k$ forces weight at least $k+1$. The corresponding bound in degree less than the characteristic is discussed on v2 p. 2.
- In equation (3) (v2, p. 4), requiring zero coefficients outside the prescribed support gives a square linear system for the coefficients of the quotient by $(X+1)^k$, once its leading coefficient is fixed. The weight bound shows that the homogeneous system has trivial kernel. Setting the leading coefficient to one then gives a unique solution, with no additional zero coefficients.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md), applied to the $k$ positions below the leading term.

## Expansion

Formalize the support uniqueness and count in Mattarei, Theorem 3 (v2, p. 2), including the stated extension to characteristic greater than the degree.

## Related results

- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)
- [An injective coefficient map preserves multiplicity at each original point](https://github.com/facebookresearch/atlas-lean/blob/efa1f254a925b1cad7879535d386912b1060f7c8/graph/roadmap/Algebra/zeros-of-polynomials/root-multiplicities-under-coefficient-maps/multiplicity-under-an-injection.md)

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://doi.org/10.1142/S0219498807002338), *Journal of Algebra and Its Applications* 6 (2007), no. 3, 469–475. Read as [arXiv:math/0512239v2](https://arxiv.org/abs/math/0512239v2); locators are for that version: Theorem 3 and the following paragraph, p. 2; proof and characteristic restriction, pp. 4–5; Lemma 1, p. 1, as recalled from Brindza.
