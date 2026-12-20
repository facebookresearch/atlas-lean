# The first finite-radius correction to the plane Radon profile of a three-dimensional wave

Let $u\in C^2(\mathbb R\times\mathbb R^3)$ be the classical solution of the wave Cauchy problem $u_{tt}=\Delta u$ on $\mathbb R^3$, with zero initial displacement and real initial velocity $g\in C_c^2(\mathbb R^3)$ supported in $|y|\le A$, $A>0$. For a unit direction $\omega$ and plane offset $p$, put

$$
 H(\omega,p)=\int_{\omega^\perp}g(v+p\omega)\,dv,\qquad
 J(\omega,p)=\int_{\omega^\perp}|v+p\omega|^2g(v+p\omega)\,dv.
$$

These are the ordinary plane Radon transforms of $g$ and of $y\mapsto |y|^2g(y)$. Define $B(\omega,p)=(\partial_p J(\omega,p)-p^2\partial_p H(\omega,p))/2$. For each $S\ge0$ there is a finite constant $C(A,S)$ such that whenever $R\ge2(1+A+S)$,

$$
 \sup_{|\omega|=1,\,|s|\le S}\left|4\pi R\,u(R+s,R\omega)-H(\omega,-s)-\frac{B(\omega,-s)}{R}\right|
 \le \frac{C(A,S)\,\|g\|_{C^2}}{R^2}.
$$

Here time is the first argument of $u$ and the norm controls the supremum of the function and its first two derivatives. Thus the leading plane is at **minus** the time offset. The order $1/R$ correction to the leading profile cannot in general be omitted, even when that leading profile vanishes at the selected plane.

## Depends on

- [Euclidean Radon transform](euclidean-radon-transform.md)
- [Classical wave Cauchy problem in Euclidean space](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/classical-wave-cauchy-problem.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/kirchhoff-formula.md)
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md)
- [Spherical mean](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md)

## Expansion

A good expansion links:

- [Finite speed of propagation and domain of dependence for the wave equation](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md), for uniqueness of the classical solution.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for the offset derivatives of the two plane transforms.
- A page for the surface measure of the graph of a $C^1$ function over an open disk (area element $\sqrt{1+|\nabla\varphi|^2}$), applied to a hemisphere of the unit sphere.
- A page for the smoothness on $\mathbb R$ of the function equal to $e^{-1/x}$ for $x>0$ and to $0$ for $x\le0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=291), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.1, (9.1.1)–(9.1.4), printed p. 281, for the convention used here: the three-dimensional Cauchy problem for the wave equation, specialized to wave speed one and zero initial displacement. The main result is derived here.
