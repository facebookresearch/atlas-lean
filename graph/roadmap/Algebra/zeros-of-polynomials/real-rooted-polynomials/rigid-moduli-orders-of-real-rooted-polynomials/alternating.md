# The coefficient signs forced by alternating root signs

Let $Q\in\mathbb R[x]$ have degree $d$ and positive leading coefficient. Assume all its coefficients are nonzero, all its roots are real, the root magnitudes are pairwise distinct and there are roots of both signs. If the signs of the roots alternate in **increasing** order of magnitude, this moduli order is rigid. The coefficient signs, in **descending** order of powers and truncated to $d+1$ positions, are as follows:

- When the last root in that order is negative, use the periodic pattern $+,+,-,-,+,+,-,-,\ldots$.
- When the last root in that order is positive, use the periodic pattern $+,-,-,+,+,-,-,+,\ldots$.

The last root means the one of **largest absolute value**. In even degree the alternating word begins and ends with opposite signs; in odd degree it begins and ends with the same sign. The mixed-sign case in degree two is included.

## Depends on

- [Reading coefficient signs and root signs in their respective orders](two-words.md)
- [When a mixed moduli order is rigid](rigidity.md)

## Proof depends on

- [Coefficient recurrence for multiplication by a linear polynomial](../../../polynomials/coefficients-of-products-with-linear-factors/get-d-mul-linear-coeff-list.md)
- [Coefficients of a product of affine linear polynomials](../../../polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)

## Expansion

Formalize the induction using the two smallest root magnitudes and the coefficient signs along the affine family in Kostov’s proof of Theorem 1(2), pp. 5–6.

## Sources

- Vladimir P. Kostov, *Hyperbolic polynomials and rigid orders of moduli*, Publ. Math. Debrecen 100 (2022), 119–128; preprint version [*Hyperbolic polynomials and rigid moduli orders*](https://arxiv.org/pdf/2008.11415v1), arXiv:2008.11415v1, §1, Notation 1 and Theorem 1(2), pp. 2–3, including its table by degree modulo four; §3, proof of part (2), pp. 5–6.
