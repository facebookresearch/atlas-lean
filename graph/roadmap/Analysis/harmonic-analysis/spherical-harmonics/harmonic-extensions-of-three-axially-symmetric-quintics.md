# Harmonic extensions of three axially symmetric quintics on the unit ball

On the ball $x^2+y^2+z^2<1$, consider the Dirichlet problem $\Delta u=0$ with one of the following data on the unit sphere:

$$g_1=x^5,\qquad g_2=x^3(y^2+z^2),\qquad g_3=x(y^2+z^2)^2.$$

Write $Q=x^2+y^2+z^2$ and define three homogeneous harmonic polynomials, of degrees one, three and five respectively,

$$H_1=x,\qquad H_3=(5x^3-3xQ)/2,\qquad H_5=(63x^5-70x^3Q+15xQ^2)/8.$$

The unique classical solutions continuous on the closed ball are

$$\begin{aligned}u_1&=\tfrac37 H_1+\tfrac49 H_3+\tfrac8{63}H_5,\\ u_2&=\tfrac6{35}H_1-\tfrac2{45}H_3-\tfrac8{63}H_5,\\ u_3&=\tfrac8{35}H_1-\tfrac{16}{45}H_3+\tfrac8{63}H_5.\end{aligned}$$

In spherical coordinates $x=\rho\sin\phi\cos\theta$, $y=\rho\sin\phi\sin\theta$, $z=\rho\cos\phi$, put $v=\sin\phi\cos\theta$. In each row the three terms $H_1,H_3,H_5$ become $\rho v$, $\rho^3(5v^3-3v)/2$ and $\rho^5(63v^5-70v^3+15v)/8$. At the center the solutions are zero.

## Depends on

- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md)
- [Is Harmonic On](../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)

## Proof depends on

- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md)

## Expansion

A good expansion links:

- the Laplacian of $x^aQ^b$ for integers $a,b\ge0$: $\Delta(x^aQ^b)=a(a-1)x^{a-2}Q^b+2b(2a+2b+1)x^aQ^{b-1}$;
- the Legendre polynomials $P_1,P_3,P_5$, with $H_j=\rho^jP_j(x/\rho)$ for $\rho>0$;
- harmonicity of the zonal polynomials $H_1,H_3,H_5$ on $\mathbb R^3$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=289), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Chapter 8, Problem 3, data (m–o) and part (iii), printed p. 279, for the setting: the Dirichlet problem for the Laplacian in the unit ball with these three boundary data, and the spherical coordinates. In (n) the printed 2 after $z$ is on the baseline; here it is read as an exponent, giving the axially symmetric quintic $x^3(y^2+z^2)$. In (iii) the second coordinate is printed as $x$; here $y=\rho\sin\phi\sin\theta$. The main result is derived here.
