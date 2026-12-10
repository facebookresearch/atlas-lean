# A negative initial slope rules out global $C^2$ Burgers flow

Let $g:\mathbb R\to[0,\infty)$ have a derivative at some $a\in\mathbb R$ with $g'(a)<0$. No $u\in C^2(\mathbb R^2;\mathbb R)$ can satisfy both

$$
u_t(t,x)+u(t,x)\,u_x(t,x)=0\quad\text{for all }(t,x)\in\mathbb R^2,
\qquad u(0,x)=g(x)\quad\text{for all }x\in\mathbb R.
$$

## Depends on

- [Burgers flux](../../../../Physics/fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/burgers-flux.md): the flux of the classical equation.
- [Space-time point](spacetime-point.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Initial-label map for the inviscid Burgers equation](initial-label-map-for-inviscid-burgers.md): the straight characteristic through each initial position.
- [Reconstruction along classical Burgers characteristics](reconstruction-along-classical-burgers-characteristics.md)
- [Negative derivative at a point: $f$ is above $f(x_0)$ just left and below it just right](../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/eventually-lt-of-has-deriv-at-neg.md)

## Expansion

Attach the intersection of the straight characteristics from two ordered labels with decreasing initial velocities used in Driver, §37.3, Example 37.23, p. 807 and Figure 37.5, p. 808.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §37.3, Example 37.23, printed p. 807, with Figure 37.5 on p. 808; the initial-value problem is equation (37.49) in Example 37.21, p. 806.
