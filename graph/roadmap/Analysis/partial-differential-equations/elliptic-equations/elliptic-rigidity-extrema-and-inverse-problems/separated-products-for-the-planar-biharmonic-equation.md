# All real separated products solving the planar biharmonic equation

Let $I,J$ be nonempty open intervals and $X\in C^4(I;\mathbb R)$, $Y\in C^4(J;\mathbb R)$. Apart from the zero solution, $u(x,y)=X(x)Y(y)$ satisfies $\Delta^2u=0$ on $I\times J$ if and only if, after possibly interchanging the coordinates, there is a real number $\lambda$ such that

$$
 X''=\lambda X,\qquad Y^{(4)}+2\lambda Y''+\lambda^2Y=0.
$$

The resulting real factors are as follows, with arbitrary real constants and neither factor identically zero:

- If $\lambda=k^2>0$, then $X=P e^{kx}+Q e^{-kx}$ and $Y=(A+By)\cos(ky)+(C+Dy)\sin(ky)$.
- If $\lambda=-k^2<0$ with $k>0$, then $X=P\cos(kx)+Q\sin(kx)$ and $Y=(A+By)e^{ky}+(C+Dy)e^{-ky}$.
- If $\lambda=0$, then $X$ is affine and $Y$ is a polynomial of degree at most three.

This classifies pure products, not sums of products or solutions of a boundary-value problem. In particular one need not assume in advance that either factor is trigonometric or nowhere zero.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in Cartesian coordinates $\Delta=\partial_x^2+\partial_y^2$, and the biharmonic equation applies this operator twice.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): each factor has four continuous classical derivatives on its own interval. No extension of either factor across the boundary of the interval is needed.

## Proof depends on

- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): differentiating the product gives $X^{(4)}Y+2X^{\prime\prime}Y^{\prime\prime}+XY^{(4)}=0$. The mixed term prevents the usual immediate separation into two scalar ratios.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): if $X$ and $X^{\prime\prime}$ are dependent as functions, $X\not\equiv0$ gives $X^{\prime\prime}=\lambda X$. Substitution and evaluation at a point where $X\ne0$ yield the displayed equation for $Y$ on all of $J$. Otherwise take $x_1,x_2$ for which $X(x_2)X^{\prime\prime}(x_1)-X(x_1)X^{\prime\prime}(x_2)\ne0$: failure for every pair, with one point fixed where $X\ne0$, would make the functions proportional. Evaluate the product identity at $x_1,x_2$, multiply by $X(x_2),X(x_1)$ respectively and subtract. The fourth derivative of $Y$ drops out and the nonzero coefficient of $Y^{\prime\prime}$ forces $Y^{\prime\prime}=\lambda Y$ for a real constant. Interchange the factors to obtain the same classification. This argument does not divide by either factor as a function.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): for $\lambda\ne0$ the characteristic polynomial for the remaining fourth-order equation is $(r^2+\lambda)^2$. Its roots $r_1,r_2$ are distinct and each is double, giving $e^{r_1y},ye^{r_1y},e^{r_2y},ye^{r_2y}$. To see independence, apply $(d/dy-r_1)^2$ to a putative relation. On $e^{r_2y}$ times affine polynomials this operator is invertible, since differentiation on affine polynomials has square zero and $r_2-r_1\ne0$. The coefficients at $r_2$ must vanish, then also those at $r_1$. The first-order companion system has four initial values and a unique solution for each, so this list exhausts the solutions. Taking real and imaginary parts of the conjugate-root pair gives the stated sine and cosine family; the second-order factor is solved by the same simple-root calculation. At $\lambda=0$ integrate $X^{\prime\prime}=0$ and $Y^{(4)}=0$. Substitution into the product identity proves sufficiency in all three cases.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=257), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 6, Problem 9(a,b), printed p. 247. Describing all real separated products solving the planar biharmonic equation is posed as an exercise in Problem 9. Appendix 6.B, Example 6.B.2, (6.B.12)–(6.B.16), pp. 243–244, illustrates the mixed term and the sine-mode reduction in a rectangle. No periodic or boundary restrictions from part (c) are imposed here.
