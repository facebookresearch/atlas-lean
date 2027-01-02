# A planar observation of the free wave determines the even part of its initial velocity

In three space dimensions let $u_{tt}=c^2\Delta u$ with $c>0$, zero initial displacement and Schwartz initial velocity $h$, and let $u$ be its classical ($C^2$) solution. Write $x=(x',y)$ with $x'\in\mathbb R^2$. Observing $u(x',0,t)$ for every $x'$ and every $t>0$ determines exactly the even part $[h(x',y)+h(x',-y)]/2$. In other words, two velocities have the same observations if and only if their difference is odd about the observation plane.

Consequently observations on any two **distinct parallel planes**, at all positive times, determine the entire Schwartz velocity. Equivalently, these statements hold for all spherical means of the velocity whose centers range over the specified planes and whose radii range over all positive numbers.

## Depends on

- [Schwartz functions and their seminorm topology](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md): the initial velocity is a Schwartz function.
- [Classical wave Cauchy problem in Euclidean space](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/classical-wave-cauchy-problem.md): the Cauchy problem and its classical solution, stated there with speed one; the rescaling $t\mapsto ct$ gives speed $c$.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the Laplacian $\Delta$ in the wave equation.
- [Spherical mean](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-mean.md): each spherical mean is normalized to have total weight one.

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/kirchhoff-formula.md)
- [Finite speed of propagation and domain of dependence for the wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md): the difference of two classical solutions with the same data vanishes in every backward cone, so the solution is unique for $t\ge0$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the rescaling $u(x,t)=w(x,ct)/c$ turns the unit-speed solution $w$ into the speed-$c$ one.
- [Spherical means centred on a plane vanish exactly for odd Schwartz functions](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/spherical-means-centred-on-a-plane-vanish-exactly-for-odd-functions.md): applied to the difference of two velocities, about the observation plane.
- [An isometry preserves the measure of every image](../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md): an orthogonal change of variables preserves surface measure, so it carries spherical means to spherical means; it moves two parallel planes to $y=0$ and $y=b$ with $b\ne0$.
- [Schwartz pullback by a linear homeomorphism](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/cone-point-asymptotics/schwartz-pullback-by-a-linear-homeomorphism.md): the velocity composed with an orthogonal map is Schwartz.

## Expansion

- Check the setting against Victor Ivrii, *Partial Differential Equations*, §§9.1.1–9.1.2, (9.1.4)–(9.1.8), printed pp. 281–282.

## Related topics

- [Wave propagators as spherical means in three dimensions](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/wave-propagators-as-spherical-means-in-three-dimensions.md): the same spherical-mean form of the solution, as an identity in $L^2(\mathbb R^3)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=291), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§9.1.1–9.1.2, (9.1.4)–(9.1.8), printed pp. 281–282, for the setting: the Cauchy problem for the three-dimensional wave equation with zero initial displacement and a given initial velocity. The main result is derived here.
