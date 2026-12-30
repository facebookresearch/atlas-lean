# The trailing monomial-basis columns span the stacked Bézout matrix

Let $P\in K[t]$ have degree $n\geq1$ over a field $K$ of characteristic zero, and let $Q_1,\ldots,Q_r\in K[t]$ have degree at most $n$, with $r\geq1$. Stack the matrices $B(P,Q_j)$ vertically, using the ordered basis $1,t,\ldots,t^{n-1}$ throughout. Write $c_1,\ldots,c_n$ for the resulting columns and $n-k$ for the rank. Then $c_{k+1},\ldots,c_n$ are linearly independent and every one of $c_1,\ldots,c_k$ belongs to their linear span.

Here $0\le k\le n$. For $k=0$ the independent family consists of all the columns and there
are no earlier columns. For $k=n$ the family is empty and its span is the zero space.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Bézout matrix of two polynomials in a chosen basis](definition.md)
- [Rank of a matrix](../../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Span of a set of vectors](../../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Submodule](../../../../modules/submodule.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Matrix rank as the rank of the column span](rank-and-column-span.md)
- [How a column dependence propagates in a monomial Bézout stack](monomial-column-shift.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)
- [A linearly independent family of as many vectors as the dimension spans the space](../../../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md)

## Sources

- Gema María Díaz-Toca and Mario Fioravanti, [*The null space of the Bezout matrix in any basis and gcd’s*](https://arxiv.org/pdf/1402.4952v1), arXiv:1402.4952v1 (20 February 2014), §4.1, Theorem 3, p. 7 (not read; unverified). The source is an unrefereed preprint.
