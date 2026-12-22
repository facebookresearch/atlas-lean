# Planar obstruction to a radial travelling-profile formula

Fix a speed $c>0$. For a twice continuously differentiable profile $\phi:\mathbb R\to\mathbb R$, put $W(r,t)=\phi(r-ct)-\phi(-r-ct)$ for $r>0$. For three spatial dimensions, $u=W/r$ solves the radial wave equation away from the center. In two spatial dimensions there is no exponent $\alpha\in\mathbb R$ for which **every** such profile gives a solution $u=r^\alpha W$ of

$$u_{tt}=c^2\bigl(u_{rr}+r^{-1}u_r\bigr)\qquad(r>0).$$

This rules out a formula with an arbitrary travelling profile. It does not rule out individual choices of $\phi$ for which the expression happens to solve the equation.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): two continuous derivatives of the profile suffice away from the center.
- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): the underlying equation is the homogeneous wave equation in two or three space dimensions, at speed $c$ after time rescaling; the profile claim is only for $r>0$ and prescribes no Cauchy data.

## Proof depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): for a radial field away from the center, differentiate along the spatial coordinate axes and sum to obtain the radial operator in each dimension.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply the real chain rule to the two travelling profiles; their difference solves the one-dimensional wave equation at speed $c$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=298), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.6, pp. 287–288, the three-dimensional reduction (9.1.24)–(9.1.25) and the immediately following comparison with dimension two. The planar radial Laplacian is the radial specialization of (6.3.3), §6.3.1, p. 219. Ivrii asserts the planar contrast in prose after (9.1.25); the obstruction to an arbitrary-profile formula is the interpretation used here. The residual calculation in the description is an independent verification.
