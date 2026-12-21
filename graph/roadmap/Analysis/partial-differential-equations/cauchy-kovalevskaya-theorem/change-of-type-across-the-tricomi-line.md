# Change of type across the Tricomi line

Consider the Tricomi equation $u_{xx}+x u_{yy}=0$ for a scalar field in the real $(x,y)$ plane. Type is pointwise here: freeze the coefficients at the point. A real second-order principal form in two variables is elliptic if its two eigenvalues have the same nonzero sign, hyperbolic if they have opposite signs, and parabolically degenerate if exactly one is zero. Its principal part is elliptic in the half-plane $x>0$ and hyperbolic in the half-plane $x<0$. On their common boundary $x=0$ the principal form has rank one: the second derivative in the $y$ direction loses its coefficient while the $x$ derivative of order two remains. This is a parabolic degeneracy of a mixed-type equation, not a heat evolution on the separating line.

## Depends on

- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): the pure second derivatives are taken in the two fixed spatial coordinates.
- [Quadratic form of a real square matrix](../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md): the type at a point is tested on the quadratic form of the coefficient matrix at that point.

## Proof depends on

- [Quadratic form of a symmetric 2 × 2 matrix](../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form-two-by-two.md): with diagonal entries $1,x$ and mixed coefficient zero, the form on a covector $(\xi,\eta)$ is $\xi^2+x\eta^2$. It is positive definite for $x>0$, indefinite for $x<0$, and at $x=0$ its null space is exactly the line $\xi=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=23), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.3.2, paragraph “Equations of the variable type” following Remark 1.3.1, (1.3.19), printed p. 13. The pointwise type test is introduced on pp. 10–11.
