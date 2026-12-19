# Harmonic extensions of two quartics on the unit sphere

On the unit ball in $\mathbb R^3$, take Dirichlet data $g_1=x^4+y^4+z^4$ or $g_2=(x^2-y^2)^2$ on the unit sphere. Put $Q=x^2+y^2+z^2$ and $K=\tfrac4{21}(x^2+y^2-2z^2)$. The unique harmonic solutions continuous on the closed ball, displayed as sums of homogeneous harmonic polynomials, are

$$u_1=\frac35+\left(g_1-\frac35Q^2\right),\qquad u_2=\frac4{15}+K+\left(g_2-QK-\frac4{15}Q^2\right).$$

Here $g_1,g_2$ on the right denote the same quartic polynomials evaluated throughout the ball. The degree-two term is absent in the first solution but not in the second. In spherical coordinates write the unit direction as $(v,w,h)=(\sin\phi\cos\theta,\sin\phi\sin\theta,\cos\phi)$ and the radius as $\rho$. Set $k=\tfrac4{21}(1-3h^2)$. Then

$$\begin{aligned}u_1&=\tfrac35+\rho^4(v^4+w^4+h^4-\tfrac35),\\ u_2&=\tfrac4{15}+\rho^2k+\rho^4\big((v^2-w^2)^2-k-\tfrac4{15}\big).\end{aligned}$$

At the center the values are $3/5$ and $4/15$ respectively.

## Depends on

- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md)
- [Is Harmonic On](../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md)

## Expansion

A good expansion links:

- the product rule for the Laplacian, $\Delta(PR)=R\,\Delta P+2\nabla P\cdot\nabla R+P\,\Delta R$, for real polynomials;
- Euler's identity $x\cdot\nabla P=dP$ for a homogeneous polynomial $P$ of degree $d$, and $P(\rho v)=\rho^dP(v)$;
- the uniqueness of the homogeneous components of a polynomial.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=289), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Chapter 8, Problem 3(i–iii), data (d) and (l), printed p. 279, for the two boundary data and the three tasks: solving the Dirichlet problem in the ball, writing the solution as a sum of homogeneous harmonic polynomials, and passing to spherical coordinates.

The main result is derived here.
