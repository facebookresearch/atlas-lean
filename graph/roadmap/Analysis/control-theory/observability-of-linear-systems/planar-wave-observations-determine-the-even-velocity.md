# A planar observation of the free wave determines the even part of its initial velocity

In three space dimensions let $u_{tt}=c^2\Delta u$ with $c>0$, zero initial displacement and Schwartz initial velocity $h$, and let $u$ be its classical ($C^2$) solution. Write $x=(x',y)$ with $x'\in\mathbb R^2$. Observing $u(x',0,t)$ for every $x'$ and every $t>0$ determines exactly the even part $[h(x',y)+h(x',-y)]/2$. In other words, two velocities have the same observations if and only if their difference is odd about the observation plane.

Consequently observations on any two **distinct parallel planes**, at all positive times, determine the entire Schwartz velocity. Equivalently, these statements hold for all spherical means of the velocity whose centers range over the specified planes and whose radii range over all positive numbers.

## Depends on

- [Schwartz functions and their seminorm topology](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md): the initial velocity is a Schwartz function.
- [Classical wave Cauchy problem in Euclidean space](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/classical-wave-cauchy-problem.md): the Cauchy problem and its classical solution, stated there with speed one; the rescaling $t\mapsto ct$ gives speed $c$.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the Laplacian $\Delta$ in the wave equation.
- [Spherical mean](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md): each spherical mean is normalized to have total weight one.

## Proof depends on

- [Sine and cosine propagators for the free wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/sine-and-cosine-wave-propagators.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Kirchhoff’s formula for the three-dimensional wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/kirchhoff-formula.md)

## Expansion

A good expansion links:

- a page for the uniqueness of classical solutions of the wave Cauchy problem, by finite propagation speed;
- a page for the Fourier form of spherical means, $\frac1{4\pi}\int_{S^2}e^{i\rho\omega\cdot\zeta}\,d\sigma(\omega)=\sin(\rho|\zeta|)/(\rho|\zeta|)$;
- a page for the uniqueness theorem for the Fourier transform on $L^1$;
- a page showing that a Schwartz function has vanishing spherical means at all centres on a plane and all radii exactly when it is odd about that plane;
- [Wave propagators as spherical means in three dimensions](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/wave-propagators-as-spherical-means-in-three-dimensions.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=291), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§9.1.1–9.1.2, (9.1.4)–(9.1.8), printed pp. 281–282, for the setting: the Cauchy problem for the three-dimensional wave equation with zero initial displacement and a given initial velocity. The main result is derived here.
