# Static wave forcing recovers the Newton potential in finite local time

Let $f$ be a smooth, compactly supported real function on $\mathbb R^3$. The unit-speed wave with time-independent forcing $u_{tt}-\Delta_xu=f$ and zero initial displacement and velocity has the classical solution

$$u(t,x)=\frac1{4\pi}\int_{|x-y|<t}\frac{f(y)}{|x-y|}\,dy\qquad(t>0).$$

Here $\Delta_x=\sum_{j=1}^3\partial_{x_j}^2$ differentiates only in space, and a classical solution is a function $u\in C^2([0,\infty)\times\mathbb R^3)$, with derivatives in $t$ taken one-sided at $t=0$, that satisfies $u_{tt}-\Delta_xu=f$ for $t>0$ and $u(0,x)=\partial_tu(0,x)=0$ for every $x$; there is exactly one such solution.

If $R\ge0$, $\operatorname{supp} f\subseteq\{|y|\le R\}$ and $|x|\le L$, then for every $t>R+L$ this is exactly the time-independent Newton potential

$$U(x)=\frac1{4\pi}\int_{\mathbb R^3}\frac{f(y)}{|x-y|}\,dy,\qquad -\Delta U=f.$$

The time bound is uniform on each bounded observation set, not on all of space. The kernel is positive for $-\Delta$; for the convention $\Delta U=f$ its sign is reversed.

## Depends on

- [Euclidean three-space](../harmonic-extension-to-a-half-space/r3.md): the distance, volume and spatial Laplacian are Euclidean in three variables.
- [Classical wave Cauchy problem in Euclidean space](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/classical-wave-cauchy-problem.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Change of variables to spherical coordinates](../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md)
- [Green's second identity](../green-s-identities-and-green-s-functions/second-green-identity.md)
- [The function 1/|x| is harmonic on ℝ³ away from the origin](laplacian-inv-norm-eq-zero.md)

## Expansion

A good expansion links:

- a page for the spherical-mean form of the ball integral: $u(t,x)=\int_0^tW(r,x)\,dr$ with $W(r,x)=\frac r{4\pi}\int_{S^2}f(x-r\omega)\,d\omega$, smooth up to $t=0$;
- a page for the ball integral of $\Delta g$ against $1/(4\pi|z|)$: for smooth compactly supported $g$ and $t>0$, it equals the sphere terms at $|z|=t$ minus $g(0)$;
- a page stating that the Newton potential of a smooth compactly supported $f$ on $\mathbb R^3$ is smooth and satisfies $-\Delta U=f$;
- a page for uniqueness of the classical solution of the forced wave Cauchy problem with zero data on $\mathbb R^3$;
- [Finite speed of propagation and domain of dependence for the wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md) and [Wave Energy](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md), for the energy argument behind uniqueness;
- [The Newton potential is harmonic away from the origin](newton-potential-harmonic.md), for the kernel and its sign convention;
- [Retarded potential for the forced three-dimensional wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/retarded-potential-for-the-forced-wave.md), the operator form of the same forced solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.3, (7.2.10)–(7.2.13), p. 255, for the Laplacian convention.

The main result is derived here.
