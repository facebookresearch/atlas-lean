# Cyclic resultants determine a reciprocal polynomial

A nonzero polynomial $h$ of degree $d$ is reciprocal here if $X^d h(X^{-1})=h(X)$: its coefficient list is unchanged by reversal. Let $f,g\in\mathbb C[X]$ be nonzero reciprocal polynomials. Suppose neither has a root of unity as a zero. If their cyclic resultants are equal term by term for every positive index, then $f=g$.

There is no monic hypothesis. Equality with the ordinary reversal is required of **both** polynomials; neither complex conjugation nor passage to the absolute values of the resultants is part of the statement.

## Depends on

- [The cyclic resultant sequence of a polynomial](cyclic-sequence.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)

## Proof depends on

- [The factor reversal describing equality of cyclic resultants](factor-description.md)
- [Reading cyclic resultants from the roots](root-product.md)

## Expansion

Apply Hillar’s reversal comparison and use the nonzero first resultant to exclude the opposite sign as in the proof of Corollary 1.12, p. 4.

## Related results

- [Monic rational polynomials determined by resultant magnitudes](../monic-polynomials-determined-by-resultant-magnit/eq-of-forall-abs-resultant-x-pow-add-c-l.md)

## Sources

- Christopher J. Hillar, [*Cyclic Resultants*](https://arxiv.org/pdf/math/0401220v3), J. Symbolic Comput. 39 (2005), 653–669; arXiv:math/0401220v3, §1, p. 2, for the reversal convention, and Corollary 1.12 with its proof, p. 4.
