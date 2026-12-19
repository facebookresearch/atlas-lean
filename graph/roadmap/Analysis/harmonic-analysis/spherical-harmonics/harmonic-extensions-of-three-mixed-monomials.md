# Harmonic extensions of three mixed monomials on the unit sphere

Prescribe $xyz$, $x^2yz$ or $x^3yz$ on the unit sphere in $\mathbb R^3$ and solve the Dirichlet problem for the Laplacian in the unit ball, in the class of harmonic functions continuous on its closure. Put $Q=x^2+y^2+z^2$. The three unique extensions, written as sums of homogeneous harmonic polynomials, are respectively

$$
\begin{aligned}
u_1 &= xyz,\\
u_2 &= \left(x^2yz-\tfrac17 Qyz\right)+\tfrac17 yz,\\
u_3 &= \left(x^3yz-\tfrac13 Qxyz\right)+\tfrac13 xyz.
\end{aligned}
$$

In spherical coordinates let $(a,b,c)=(\sin\phi\cos\theta,\sin\phi\sin\theta,\cos\phi)$ be the unit direction and $\rho$ the radius. The same three extensions are

$$
\rho^3abc,\qquad bc\left[\rho^4(a^2-1/7)+\rho^2/7\right],\qquad abc\left[\rho^5(a^2-1/3)+\rho^3/3\right].
$$

All three vanish at the center.

## Depends on

- [Euclidean three-space](../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md)
- [Laplacian on real polynomials](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)
- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Uniqueness for the Dirichlet problem for Poisson's equation](../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=289), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Chapter 8, Problem 3(i)–(iii), data (c), (g) and (j), printed p. 279, which poses these three Dirichlet problems in the unit ball, and their spherical-coordinate form, as an exercise and gives no solutions.

The main result is derived here.

## Expansion

A good expansion links:

- Euler's identity $x\partial_xP+y\partial_yP+z\partial_zP=mP$ for a homogeneous polynomial $P$ of degree $m$ on all of $\mathbb R^3$, extending [Euler's identity in coordinates](../../real-functions/multivariable-calculus/euler-s-identity-for-positively-homogeneous-func/sum-mul-fderiv-single.md) beyond the positive orthant.
- The identity $\Delta(QH)=(4m+6)H$ for a homogeneous harmonic polynomial $H$ of degree $m$ on $\mathbb R^3$.
- A page for spherical coordinates $(x,y,z)=\rho(\sin\phi\cos\theta,\sin\phi\sin\theta,\cos\phi)$ on $\mathbb R^3$.
