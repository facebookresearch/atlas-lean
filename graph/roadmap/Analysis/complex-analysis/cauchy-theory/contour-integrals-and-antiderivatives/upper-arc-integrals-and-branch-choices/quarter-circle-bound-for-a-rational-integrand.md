# Quarter-circle bound for a rational integrand

Let $C$ be the first-quadrant arc $z=2e^{it}$, $0\le t\le\pi/2$, traversed from $2$ to $2i$. Then

$$
\left|\int_C\frac{dz}{z^2-1}\right|\le\frac{\pi}{3}.
$$

For a smooth parametrization $z=\gamma(t)$ on $[a,b]$, the oriented contour integral of $g$ is $\int_a^b g(\gamma(t))\gamma'(t)\,dt$.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md): the arc is part of a circle in the complex plane.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration is with respect to the oriented real parameter interval.

## Proof depends on

- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the reverse triangle bound gives $|z^2-1|\ge3$ on this arc.
- [Length of a $C^1$ curve](../../../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md): the arc has length $\pi$.
- [ML estimate for contour integrals](../norm-contour-integral-le.md): on the unit parameter interval the constant speed is $\pi$ and the integrand has modulus at most $1/3$.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 4, [“Complex Integration,” subsection “Properties”](https://complex-analysis.com/content/complex_integration.html#section4), Example 3, first-quadrant circular arc and its ML estimate.
