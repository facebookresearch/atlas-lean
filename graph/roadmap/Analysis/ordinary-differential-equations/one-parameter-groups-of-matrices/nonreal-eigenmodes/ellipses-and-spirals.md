# Ellipses and spirals of a planar linear system

Let $x'=Ax$ on the real plane, with $A$ a constant real $2\times2$ matrix having eigenvalues $a\pm ib$, $b\ne0$. For a solution with $x(0)\ne0$, the sign of $a$ distinguishes three phase portraits:

- When $a=0$, the trajectory runs around an ellipse centered at the origin (possibly a circle). The origin is a center.
- When $a>0$, the trajectory winds around the origin and its distance from the origin tends to infinity as time tends to infinity. The origin is a spiral source.
- When $a<0$, the trajectory winds around the origin while tending to it as time tends to infinity. The origin is a spiral sink.

Here “winds around the origin” means that the direction $x(t)/\|x(t)\|$ makes arbitrarily many complete turns as $t\to+\infty$. No particular orientation or monotonicity of the Euclidean distance is asserted.

## Depends on

- [Homogeneous first-order system with constant matrix coefficients](../homogeneous-system-with-a-constant-coefficient-matrix.md)
- [Matrix Operator](../../linear-systems-and-fundamental-matrices/matrix-operator.md)
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md): eigenvalues here are for the complexified action.
- [Types of a planar linearization](../../linear-systems-and-fundamental-matrices/linear-type.md): center, stable focus and unstable focus are the corresponding spectral types.
- [Is Periodic Orbit](../../stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): in the center case the nonconstant solution traces a closed orbit.
- [Unit circle in the plane](../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md): its invertible linear images are the centered ellipses used here.

## Proof depends on

- [Real solutions from a nonreal eigenmode](the-real-and-imaginary-solutions-of-a-complex-mode.md): every planar solution is a real linear combination of the two sine–cosine modes with common factor $e^{at}$.
- [Decaying exponential tends to zero](../../linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): for $a<0$ the factor tends to zero, and for $a>0$ its reciprocal does.

## Related topics

- [Trace–determinant classification of a planar linearization](../../linear-systems-and-fundamental-matrices/linear-type-2.md): gives the spectral classification without describing the orbit shapes.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §3.5, cases 4–6, pp. 148–150, Figures 3.9–3.11 and Table 3.1 on p. 150; §3.4.3, Theorem 3.4.2 and the planar general solution on p. 145.
