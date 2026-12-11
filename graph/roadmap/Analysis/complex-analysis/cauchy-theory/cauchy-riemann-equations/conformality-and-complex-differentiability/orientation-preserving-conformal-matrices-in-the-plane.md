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

- [Dot product on the plane](../../../../../Biology/epidemiology/stochastic-epidemic-models/diffusion-approximation-of-the-stochastic-sir-ep/dot.md): the coordinate formula for the dot product; here the norm is its Euclidean norm.
- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md): orientation preservation is positivity of the real determinant.
- [Plane rotation matrix for stress transformation](../../../../../Physics/elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/rotation-matrix2.md): the rotation displayed here uses the negative of the angle in the passive coordinate-axis convention.

## Proof depends on

- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): in dimension two the determinant distinguishes the two possible orientations of perpendicular columns of equal length.
- [The plane rotation matrix is orthogonal (left form)](../../../../../Physics/elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/rotation-matrix2-transpose-mul.md): a rotation preserves the Euclidean dot product.

## Expansion

Attach the perpendicular-column argument used in the proof of (a) ⇒ (b), and the unit-circle parametrization needed for the rotation form in (c).

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=12), MAT 205A, 14 May 2020, §3.2, Lemma 2(a)–(c), printed p. 9. The lemma states all three equivalent conditions; (a) ⇒ (b) is proved there, and the remaining implications (b) ⇔ (c) and (b) ⇒ (a) are posed as an exercise in Exercise 3 immediately below it.
