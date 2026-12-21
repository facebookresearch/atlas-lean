# Vanishing upper semicircle integral of a square-root quotient

For $R>1$, let $C_R$ run from $R$ to $-R$ along $z=Re^{it}$, $0\le t\le\pi$. Use the square-root branch $z^{1/2}=\sqrt r\,e^{i\theta/2}$ for $z=re^{i\theta}$ with $r>0$ and $-\pi/2<\theta<3\pi/2$. Then

$$
\left|\int_{C_R}\frac{z^{1/2}}{z^2+1}\,dz\right|
\le\frac{\pi R\sqrt R}{R^2-1},
\qquad
\lim_{R\to\infty}\int_{C_R}\frac{z^{1/2}}{z^2+1}\,dz=0.
$$

For a smooth parametrization $z=\gamma(t)$ on $[a,b]$, the oriented contour integral of $g$ is $\int_a^b g(\gamma(t))\gamma'(t)\,dt$.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md): the arc is part of a circle in the complex plane.
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): the radial square root is positive for positive radii.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration is with respect to the oriented real parameter interval.

## Proof depends on

- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the triangle inequality gives $|z^2+1|\ge R^2-1$, while the square root has modulus $\sqrt R$.
- [Length of a $C^1$ curve](../../../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md): the semicircle has length $\pi R$.
- [ML estimate for contour integrals](../norm-contour-integral-le.md): using constant speed $\pi R$ on the unit parameter interval yields the stated upper bound.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 4, [“Complex Integration,” subsection “Properties”](https://complex-analysis.com/content/complex_integration.html#section4), Example 4, branch convention, semicircle estimate and final limit.
