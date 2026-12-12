# Harmonic extensions of three axially symmetric quintics on the unit ball

On the ball $x^2+y^2+z^2<1$, consider the Dirichlet problem $\Delta u=0$ with one of the following data on the unit sphere:

$$g_1=x^5,\qquad g_2=x^3(y^2+z^2),\qquad g_3=x(y^2+z^2)^2.$$

Write $Q=x^2+y^2+z^2$ and define three homogeneous harmonic polynomials, of degrees one, three and five respectively,

$$H_1=x,\qquad H_3=(5x^3-3xQ)/2,\qquad H_5=(63x^5-70x^3Q+15xQ^2)/8.$$

The unique classical solutions continuous on the closed ball are

$$\begin{aligned}u_1&=\tfrac37 H_1+\tfrac49 H_3+\tfrac8{63}H_5,\\ u_2&=\tfrac6{35}H_1-\tfrac2{45}H_3-\tfrac8{63}H_5,\\ u_3&=\tfrac8{35}H_1-\tfrac{16}{45}H_3+\tfrac8{63}H_5.\end{aligned}$$

In spherical coordinates $x=\rho\sin\phi\cos\theta$, $y=\rho\sin\phi\sin\theta$, $z=\rho\cos\phi$, put $v=\sin\phi\cos\theta$. In each row the three terms $H_1,H_3,H_5$ become $\rho v$, $\rho^3(5v^3-3v)/2$ and $\rho^5(63v^5-70v^3+15v)/8$. At the center the solutions are zero.

## Depends on

- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md): the squared radius is one on the boundary, but varies in the interior.
- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): the Euclidean Laplacian must vanish at every interior point. Homogeneity of degree $j$ means scaling the argument by $t$ multiplies the value by $t^j$.

## Proof depends on

- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md): apply the sum of the three second partial derivatives. One has $\Delta x^3=6x$, $\Delta(xQ)=10x$, $\Delta x^5=20x^3$, $\Delta(x^3Q)=18x^3+6xQ$ and $\Delta(xQ^2)=28xQ$. Substitution cancels each term in $\Delta H_3$ and $\Delta H_5$; $H_1$ is linear. Thus every row is harmonic. At $Q=1$, expanding the three rows gives $x^5$, $x^3-x^5$, and $x-2x^3+x^5$, respectively. Since $y^2+z^2=1-x^2$ there, these are precisely the three required traces.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md): the displayed polynomials give existence. The uniqueness theorem with zero forcing on the bounded open unit ball shows that no other classical solution continuous up to the boundary has the same trace. Substitution of the spherical coordinates into each homogeneous term gives its stated radial power and angular polynomial.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=289), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The extension, homogeneous decomposition and spherical-coordinate expression are posed as an exercise in Chapter 8, Problem 3(i–iii), data (m–o), printed p. 279. In (n) the printed 2 after $z$ is on the baseline; here it is read as an exponent, giving the axially symmetric quintic $x^3(y^2+z^2)$. In (iii) the second coordinate is printed as $x$; the formula above uses $y=\rho\sin\phi\sin\theta$. See also §8.1, pp. 269–270, for separation by homogeneous harmonic degree.
