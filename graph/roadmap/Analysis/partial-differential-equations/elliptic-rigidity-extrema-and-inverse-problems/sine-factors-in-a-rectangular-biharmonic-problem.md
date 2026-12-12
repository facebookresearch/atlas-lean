# Sine factors in a rectangular biharmonic problem

On the rectangle $0<x<\pi$, $0<y<b$ with $b>0$, consider $\Delta^2 u=0$ with $u=u_{xx}=0$ on the two vertical edges. For a classical product $u(x,y)=X(x)Y(y)$, with both factors four times continuously differentiable up to their endpoints, the interior equation is

$$X^{(4)}Y+2X''Y''+XY^{(4)}=0.$$

The middle term involves derivatives of both factors. Nevertheless, for every integer $n\ge1$, taking $X(x)=\sin(nx)$ satisfies both vertical-edge conditions for every $Y$ and leaves an ordinary differential equation in $y$. The data at $y=0$ and $y=b$ are separate conditions; satisfying the vertical edges alone does not give a solution of the full boundary-value problem.

## Depends on

- [Sine basis functions on $[0, 1]$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): use the unnormalized Dirichlet sine on an interval of length $\pi$: put $x/\pi$ in the unit-interval function and divide by $\sqrt2$.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the planar Cartesian Laplacian is the sum of the two coordinate second derivatives; the biharmonic operator applies it twice.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): each pair of $x$ derivatives preserves the sine factor up to a constant, so its second derivative also vanishes at both vertical ends.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): the separated factors depend on different variables. Applying the Laplacian twice to their product yields the two equal mixed contributions in the displayed identity, without dividing at a node of the sine.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=253), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.B, Example 6.B.2, (6.B.12)–(6.B.15), p. 243, and the choice of the transverse sine immediately before (6.B.16), p. 244. These are the homogeneous equation, the two side conditions, and the undivided product identity; the subsequent printed profile formulas are not used as statements here.
