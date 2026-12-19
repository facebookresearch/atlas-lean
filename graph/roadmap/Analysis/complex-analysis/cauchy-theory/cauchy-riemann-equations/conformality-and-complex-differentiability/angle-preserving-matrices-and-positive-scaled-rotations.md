# Orientation-preserving conformal matrices in the plane

For a real $2\times2$ matrix $A$, the following are equivalent.

1. $\det A>0$ and $A$ preserves the angle between each pair of nonzero vectors. With the Euclidean dot product and its norm, this means

    $$
    \frac{\langle Av,Aw\rangle}{\|Av\|\,\|Aw\|}=\frac{\langle v,w\rangle}{\|v\|\,\|w\|}\qquad(v,w\ne0).
    $$

2. $A=\begin{pmatrix}a&b\\-b&a\end{pmatrix}$ for real $a,b$ with $a^2+b^2>0$.
3. There are $r>0$ and $\theta\in\mathbb R$ such that

    $$
    A=r\begin{pmatrix}\cos\theta&-\sin\theta\\ \sin\theta&\cos\theta\end{pmatrix}.
    $$

## Depends on

- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [The angle from the normalised inner product](../../../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)
- [Real planar rotation matrices](../../../../../LinearAlgebra/special-matrices/rotation-matrices/real-planar-rotation-matrices.md)

## Proof depends on

- [Columns of an angle-preserving plane matrix with positive determinant](columns-of-a-positive-orientation-angle-preserver.md)
- [Modulus of a complex number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)
- [Real part from modulus and principal argument](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/real-part-from-modulus-and-principal-argument.md)
- [Imaginary part from modulus and principal argument](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/imaginary-part-from-modulus-and-principal-argument.md)
- [Identities of planar rotation matrices](../../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md)
- [Angle preservation by conformal linear maps](../../../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/conformal-maps-preserve-angles/angle-preservation-by-conformal-linear-maps.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=12), MAT 205A, 14 May 2020, §3.2, Lemma 2(a)–(c), printed p. 9. The lemma states the equivalence and proves (a) ⇒ (b). Exercise 3 on the same page asks for (b) ⇔ (c) and (b) ⇒ (a).
