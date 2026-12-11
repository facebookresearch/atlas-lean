# A cubic velocity term turns a linear center into a spiral source

Consider the real planar oscillator

$$
 x'=y,\qquad y'=-x+y^3.
$$

Its only equilibrium is $(0,0)$. The linearization there has matrix

$$
 \begin{pmatrix}0&1\\-1&0\end{pmatrix}
$$

and eigenvalues $i$ and $-i$. Its nonconstant trajectories are circles centered at the origin. For the nonlinear oscillator, however, the origin is an **unstable spiral source**: near it, nonstationary trajectories wind outward in forward time rather than closing around it. This is a local classification, not a description of trajectories far from the origin.

## Depends on

- [The Euclidean plane](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Jacobian matrix](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Characteristic roots of a planar linear system](../linear-systems-and-fundamental-matrices/is-char-root.md)
- [Types of a planar linearization](../linear-systems-and-fundamental-matrices/linear-type.md): center refers to the linearized system, not the nonlinear one.

## Proof depends on

- [Entries of the Jacobian matrix are partial derivatives](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-apply.md): differentiating the cubic term gives the lower-right entry $3y^2$; the trace vanishes at the origin and the determinant is one.

## Expansion

Attach a local argument for the outward spiraling in Example 8.2.3; the imaginary eigenvalues at the equilibrium do not establish the nonlinear conclusion.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§8.2.3, Example 8.2.3, p. 360](https://www.jirka.org/diffyqs/diffyqs.pdf#page=360) (system and Jacobian); [Figure 8.5 and its caption, p. 361](https://www.jirka.org/diffyqs/diffyqs.pdf#page=361) (nonlinear spiral source).
