# Four types of binary irreducible polynomials

For a monic irreducible $f(X)=\sum_{i=0}^n a_iX^i$ over $\mathbb F_2$, with $n\ge1$, use the ordered pair $(a_{n-1},a_1)$ to define its type:

| Pair | Type |
|---|---|
| $(1,1)$ | $(A,n)$ |
| $(0,1)$ | $(B,n)$ |
| $(1,0)$ | $(C,n)$ |
| $(0,0)$ | $(D,n)$ |

The first entry is the coefficient just below the leading one; the second is the linear coefficient. In degree one these are the constant coefficient and the leading coefficient, respectively.

## Depends on

- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Monic irreducible binary polynomials exist in every degree](../exists-monic-irreducible-zmod-two.md), for the monic irreducible binary polynomials used as inputs.

## Proof depends on

None; this is a definition.

## Expansion

Index coefficients by their powers in the original polynomial. The comparisons use the two field elements of $\mathbb F_2$ and do not require the two chosen positions to be distinct.

## Sources

- S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §1, p. 1, classification after Theorem 1.2. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
