# No hyperbolic time direction for an ultrahyperbolic principal form

Let $A$ be the real symmetric matrix of the constant second-order coefficients of a scalar linear PDE in $n\ge4$ independent variables. Its principal polynomial is $Q(\xi)=\xi^{\mathsf T}A\xi$. Suppose $A$ has at least two positive eigenvalues and at least two negative eigenvalues, counted with multiplicity. Such a principal part is called *ultrahyperbolic*, not hyperbolic.

Here hyperbolicity in a candidate time covector $e$ would require $Q(e)\ne0$ and only real roots of $t\mapsto Q(\xi+te)$ for every real covector $\xi$. No choice of $e$ satisfies these conditions. The obstruction is in the highest-order part and is unchanged by an invertible real linear change of independent variables.

## Depends on

- [Quadratic form of a real square matrix](../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Hyperbolicity in a real direction](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/cone-point-asymptotics/directional-hyperbolicity/hyperbolicity-in-a-real-direction.md)

## Proof depends on

- [Diagonalization of quadratic forms](../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)
- [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Expansion

A good expansion links:

- a page for the fact that a real symmetric matrix with at least $k$ positive eigenvalues has a $k$-dimensional subspace on which its quadratic form is positive definite;
- a page for the fact that a real quadratic form $Q$ with a hyperbolic direction $e$ such that $Q(e)>0$ has at most one positive eigenvalue;
- a page for the change of the principal matrix $A$ into $LAL^{\mathsf T}$ under the linear change of variables $y=Lx$ in a constant-coefficient second-order equation;
- [Diagonalization of quadratic forms](../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md), [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md) and the [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=33), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 1.B, §1.B.1, last paragraph on printed p. 23, for the setting and the name: a constant-coefficient second-order principal part whose coefficient matrix has at least two eigenvalues of each sign is called ultrahyperbolic. The main result is derived here.
