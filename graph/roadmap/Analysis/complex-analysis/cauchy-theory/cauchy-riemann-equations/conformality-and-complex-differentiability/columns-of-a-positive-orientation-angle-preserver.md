# Columns of an angle-preserving plane matrix with positive determinant

Let $A$ be a real $2\times2$ matrix with $\det A>0$. Suppose that for all nonzero $v,w\in\mathbb R^2$ the Euclidean inner product and norm satisfy

$$
\frac{\langle Av,Aw\rangle}{\|Av\|\,\|Aw\|}
=\frac{\langle v,w\rangle}{\|v\|\,\|w\|}.
$$

Write $u=(a,c)^{\mathsf T}$ and $t=(b,d)^{\mathsf T}$ for the first and second columns of $A$. Then

$$
\langle u,t\rangle=0,\qquad \|u\|=\|t\|>0,\qquad t=(-c,a)^{\mathsf T}.
$$

## Depends on

- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [The angle from the normalised inner product](../../../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)

## Proof depends on

- [Dimension of the orthogonal complement](../../../../hilbert-spaces/orthogonal-complement-dimension.md), for the line perpendicular to $u$ in $\mathbb R^2$, spanned by $(-c,a)^{\mathsf T}$.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=12), MAT 205A, 14 May 2020, §3.2, proof of Lemma 2(a) ⇒ (b), printed p. 9 (perpendicular columns, equality of lengths and choice of sign).
