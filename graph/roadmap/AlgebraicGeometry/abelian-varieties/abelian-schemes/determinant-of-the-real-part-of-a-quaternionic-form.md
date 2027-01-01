# Determinant of the real part of a quaternionic form

Let $N$ be the Hamilton quaternions with integer coordinates, $a,c$ positive
integers and $b=b_0+b_1i+b_2j+b_3k\in N$. Take the real part $B$ of the
Hermitian form on the right module $N^2$ with matrix
$\begin{pmatrix}a&b\\\bar b&c\end{pmatrix}$, using the coefficient of $1$
as real part. In the ordered integer basis $1,i,j,k$ of the first copy
followed by the same basis of the second copy, the Gram determinant is

$$
\det B=\bigl(ac-(b_0^2+b_1^2+b_2^2+b_3^2)\bigr)^4.
$$

No inequality between $ac$ and the sum of squares is required.

## Depends on

- [Hermitian forms on two copies of the integer quaternions](hermitian-forms-on-two-copies-of-the-integer-quaternions.md)
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Real part of a Hamilton quaternion product](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/real-part-of-a-hamilton-quaternion-product.md): the pairing $\operatorname{Re}(\bar x y)$ is the coordinate dot product.
- [A quaternion times its conjugate has no imaginary component](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/product-with-conjugate-is-scalar.md): apply the identity to $\bar b$ to evaluate the composite of the two off-diagonal blocks.
- [Block matrix on disjoint unions of row and column indices](../../../LinearAlgebra/matrix-algebra/assembling-a-matrix-from-four-blocks/row-and-column-sums-of-index-types.md): use the two ordered copies of the quaternion basis.
- [Determinant with an invertible top left block](../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/schur-complements/determinant-with-an-invertible-top-left-block.md): work over $\mathbb Q$, where $aI_4$ is invertible.

## Expansion

Identify the off-diagonal blocks as left multiplications, compute the Schur
complement and return to the integer determinant. Check the real-part
convention in the cited formula.

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), IX, 1.6, p. 207.
