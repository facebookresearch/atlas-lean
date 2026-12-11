# The trailing monomial-basis columns span the stacked Bézout matrix

Let $P\in K[t]$ have degree $n\geq1$ over a field $K$ of characteristic zero, and let $Q_1,\ldots,Q_r\in K[t]$ have degree at most $n$, with $r\geq1$. Stack the matrices $B(P,Q_j)$ vertically, using the ordered basis $1,t,\ldots,t^{n-1}$ throughout. Write $c_1,\ldots,c_n$ for the resulting columns and $n-k$ for the rank. Then $c_{k+1},\ldots,c_n$ are linearly independent and every one of $c_1,\ldots,c_k$ belongs to their linear span.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [The rank of stacked Bézout matrices gives the degree of a polynomial gcd](stacked-rank.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Submodule](../../../../modules/submodule.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Bézout matrix of two polynomials in a chosen basis](definition.md)

## Expansion

The missing inputs are the column-space description of rank and the monomial-basis column-dependence argument referenced in §4.1. The conclusion uses the displayed column order.

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §4.1, Theorem 3, p. 7.
