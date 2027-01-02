# The ordinary Wronskian criterion for polynomials in characteristic zero

Let $K$ be a field of characteristic zero and let $f_1,\ldots,f_\ell\in K[X]$ be a finite family. Write $f_j^{(i)}$ for the $i$th ordinary formal derivative, with $f_j^{(0)}=f_j$. Then

$$
\det\bigl(f_j^{(i)}\bigr)_{0\le i<\ell,\,1\le j\le\ell}\ne0
\quad\Longleftrightarrow\quad
f_1,\ldots,f_\ell\text{ are linearly independent over }K.
$$

For the empty family the determinant is $1$ and the family is independent.

## Depends on

- [Field](../../../../rings-and-fields/field.md), here with the natural map $\mathbb Z\to K$ injective.
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), with the matrix transposed so that rows index derivative orders.

## Proof depends on

- [A polynomial basis with distinct least exponents](distinct-least-exponents.md), for an invertible change of columns over $K$.
- [The first nonzero coefficient of a polynomial Wronskian](first-wronskian-coefficient.md), applied after the change of columns.
- `Polynomial.iterate_derivative_sum`, `Polynomial.iterate_derivative_smul` and `Matrix.det_mul` in Mathlib, for the identity $W(fA)=W(f)\det A$ when $A$ has entries in $K$.
- `Polynomial.linearIndependent_of_polynomialWronskian_ne_zero` in `MathlibExt.Algebra.Polynomial.FoldedWronskian` proves the implication from nonvanishing over any field. A constant linear relation among the polynomials gives the same relation among the derivative columns.

## Sources

[Conventions for the ordinary Wronskian](README.md#conventions-for-the-ordinary-wronskian). The equivalence over an arbitrary field of characteristic zero is derived here. `SecantConjecture.wronskian_ne_zero` in `MathlibExt.AlgebraicGeometry.SecantConjecture.PolynomialWronskian` proves nonvanishing from independence over $\mathbb C$ using distinct degrees rather than least exponents.
