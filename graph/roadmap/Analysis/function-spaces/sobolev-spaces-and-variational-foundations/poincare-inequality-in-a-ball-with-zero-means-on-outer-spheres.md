# Poincaré inequality in a ball for functions with zero means on the outer spheres

Let $a>0$ and let $f:\mathbb R^3\to\mathbb R$ be continuously differentiable with $|x|\,|f(x)|$ bounded. Suppose that for every $r\ge a$ the mean of $f$ over the sphere $|x|=r$ is $0$. Then

$$
\int_{|x|<a}f^2\,dx\le\frac{a^2}{\pi^2}\int_{\mathbb R^3}|\nabla f|^2\,dx ,
$$

where the right side may be infinite. The constant $a^2/\pi^2$ is the best possible.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Polar coordinates for additive Haar measure](../../harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md)
- For $x=r\omega$ with $r>0$ and $|\omega|=1$, $|\nabla f(x)|^2=(\partial_rf)^2+r^{-2}|\nabla_S(f(r\,\cdot))(\omega)|^2$, the decomposition of the gradient into its radial and its tangential part
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for the derivative of the spherical means in $r$
- [Wirtinger's inequality on an interval, with a continuous derivative within the interval](../../inequalities/wirtinger-inequality-icc.md), for the mean of $f$ over the spheres of radius less than $a$
- [Poincaré inequality on the round sphere](../../harmonic-analysis/spherical-harmonics/poincare-inequality-on-the-round-sphere.md), with the constant $2$ on $S^2$, for $f$ minus its spherical means

## Expansion

The proof splits $f$ into its spherical means and the rest. For the rest it compares each radial profile with the first spherical Bessel function inside the ball and with $r^{-2}$ outside. Look for a published form of the statement.

## Related topics

- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](poincare-wirtinger-inequality-on-domains.md)

## Sources

- L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*, Archive for Rational Mechanics and Analysis 5 (1960), 286–292 (not read; unverified): background, for the best constant in a Poincaré inequality.
- The statement and its proof are derived here.
