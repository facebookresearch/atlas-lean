# A unimodular quaternionic form divisible by a given integer

Let $d \ge 1$ be an integer and $N = \mathbb{Z} \oplus \mathbb{Z} i \oplus \mathbb{Z} j \oplus \mathbb{Z} k$ the ring of quaternions $x_0 + x_1 i + x_2 j + x_3 k$ with $x_0, x_1, x_2, x_3 \in \mathbb{Z}$, a free $\mathbb{Z}$-module of rank $4$. Then there is a symmetric positive definite bilinear form $B$ on $N \oplus N$ with $\det B = 1$ whose restriction to $\{0\} \times N$ is divisible by $d$.

## Depends on

- [Quaternion conjugation in coordinates](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/conjugation-in-coordinates.md): the integer lattice has parameters $(-1,0,-1)$ in this presentation.
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md): test the Gram matrix in the two copies of the coordinate basis.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Lagrange's four-square theorem](../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md): represent $d-1$, allowing all four entries to vanish when $d=1$.
- [Hermitian forms on two copies of the integer quaternions](hermitian-forms-on-two-copies-of-the-integer-quaternions.md): use diagonal entries $1,d$ and the quaternion with those four coordinates.
- [Determinant of the real part of a quaternionic form](determinant-of-the-real-part-of-a-quaternionic-form.md): compute the determinant of the resulting integral pairing.
- [Real part of a Hamilton quaternion product](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/real-part-of-a-hamilton-quaternion-product.md): complete the square in the first quaternion variable to test positivity.
- [A quaternion times its conjugate has no imaginary component](../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/product-with-conjugate-is-scalar.md): evaluate the squared length after left multiplication by the chosen quaternion.

## Expansion

Verify the construction with diagonal entries $1,d$ against the cited argument,
including divisibility of every pairing on the second copy, not just of the
diagonal values.

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129, 1985, <https://www.numdam.org/item/AST_1985__129__1_0/>: Chapter IX, 1.6, pp. 207–208.
