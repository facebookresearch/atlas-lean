# Principal square-root integral on an upper semicircle

Let $C$ be the upper semicircle $z=3e^{it}$, $0\le t\le\pi$, traversed from $3$ to $-3$. Use the principal square root $z^{1/2}=\sqrt r\,e^{i\theta/2}$ for $z=re^{i\theta}$ with $r>0$ and $-\pi<\theta<\pi$. Although $-3$ is on its cut, the contour integral exists and

$$
\int_C z^{1/2}\,dz=-2\sqrt3\,(1+i).
$$

At the final parameter the integrand of the real-parameter integral is taken by its left-hand limit; this does not assign a principal-branch value at $-3$.

For a smooth parametrization $z=\gamma(t)$ on $[a,b]$, the oriented contour integral of $g$ is $\int_a^b g(\gamma(t))\gamma'(t)\,dt$.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md): the arc is part of a circle in the complex plane.
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): the radial square root determines the specified branch.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration is with respect to the oriented real parameter interval.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): the branch uses the principal argument off the nonpositive real axis.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiate the parametrization and the exponential primitive of the pulled-back integrand.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): evaluate that primitive at the oriented endpoints after taking the one-sided limit.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 4, [“Integrals of Functions with Branch Cuts,” Example 1](https://complex-analysis.com/content/integrals_of_functions_with_branch_cuts.html#section1), the radius-three parametrization, the one-sided endpoint calculation and the final value.
