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
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Spherical mean](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md)
- [Finite speed of propagation and domain of dependence for the wave equation](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md), for the uniqueness of the classical solution
- [Spherical means far from the support as plane integrals](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-means-far-from-the-support-as-plane-integrals.md), for the solution as an integral over a disc in $\omega^\perp$
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for $\partial_pH$ and $\partial_pJ$
- [Smoothness of the one-sided exponential](../../../calculus-in-normed-spaces/smooth-maps/smoothness-of-the-one-sided-exponential.md), for data with a zero leading profile and a nonzero correction

## Expansion

The prerequisites have pages, listed above. The proof expands the plane integral in powers of $1/R$ through order $1/R$, with a remainder of order $R^{-2}$. It remains to compare the correction $B$ with the second profile in the article of Lindblad and Schlue cited below, for these Cauchy data, and to look for a published form of the remainder estimate.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=291), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.1, (9.1.1)–(9.1.4), printed p. 281, for the convention used here: the three-dimensional Cauchy problem for the wave equation, specialized to wave speed one and zero initial displacement.
- D. Baskin and A. Sá Barreto, *Radiation fields for semilinear wave equations*, arXiv:1208.2743v2 (19 December 2012), §2, formula `formula1`, for the plane Radon transform of the velocity data and the factor $1/(4π)$. Their radiation field differentiates the unscaled profile in $s$. Here the undifferentiated leading term of $R u(R+s,Rω)$ is $+H(ω,-s)/(4π)$, with the sign fixed by the Kirchhoff formula for the Cauchy problem above.
- H. Lindblad and V. Schlue, arXiv:1711.00822v3 (23 February 2021), §4, `eq:improvedlinearexpansion` and `eq:F1homogeneouscondition`, for the two-term expansion and the transport equation in their radiation coordinate. They normalize the second profile to vanish at coordinate zero; that choice does not specify the integration constant for these Cauchy data.

The main result consists of the plane-transform expression for $B$ for data $(0,g)$, the uniform $C^2$ remainder estimate with its explicit radius threshold, and the example in which the correction is nonzero on a plane with zero leading profile. The main result is derived here.
