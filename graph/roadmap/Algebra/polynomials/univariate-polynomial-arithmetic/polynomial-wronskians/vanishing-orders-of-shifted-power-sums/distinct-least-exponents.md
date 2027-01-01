# A polynomial basis with distinct least exponents

Let $K$ be a field and let $f_1,\ldots,f_\ell\in K[X]$ be linearly independent over $K$, with $\ell\ge 1$. There are an invertible $\ell\times\ell$ matrix $A$ over $K$ and nonnegative integers $d_1<\cdots<d_\ell$ such that the polynomials

$$
g_j=\sum_{k=1}^\ell f_k A_{kj}
$$

satisfy $[X^m]g_j=0$ for $0\le m<d_j$ and

$$
[X^{d_i}]g_j=\begin{cases}1&i=j,\\0&i\ne j.\end{cases}
$$

Here $[X^m]$ takes the coefficient of $X^m$. In particular, $d_j$ is the least exponent of a nonzero term of $g_j$.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Existence of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md), with one row per polynomial and columns in increasing order of exponent.
- [Pivot columns of a reduced row echelon matrix](../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/col-eq-single-of-is-leading-entry.md), for the coefficients at every $d_i$.

## Related results

- [Reduction to distinct leading monomials](../../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/generalized-wronskians-of-formal-power-series/reduction-to-distinct-leading-monomials.md) treats formal series in characteristic zero and does not prescribe the full matrix of pivot coefficients.

## Sources

For the change of columns, see [Conventions for the ordinary Wronskian](README.md#conventions-for-the-ordinary-wronskian). The normalized basis over an arbitrary field is derived here.
