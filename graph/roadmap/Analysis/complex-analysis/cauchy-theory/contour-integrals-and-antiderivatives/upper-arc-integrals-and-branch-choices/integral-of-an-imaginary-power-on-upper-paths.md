# Integral of an imaginary power on upper paths

Let $C$ be any oriented piecewise smooth contour from $-1$ to $1$ whose parametrization has strictly positive imaginary part at every interior parameter value. On the open part of the path take $z^i=\exp(i\operatorname{Log}z)$, where $\operatorname{Log}(re^{i\theta})=\ln r+i\theta$ with $r>0$ and $-\pi<\theta<\pi$. Use the continuation from above at $-1$: the logarithm with $-\pi/2<\theta<3\pi/2$ agrees along the open path and is defined at both endpoints. Then

$$
\int_C z^i\,dz=\frac{1+e^{-\pi}}{2}(1-i).
$$

A piecewise smooth contour is a continuous parametrized path on a compact interval with a finite subdivision into smooth pieces. Its integral is the sum of the integrals $\int_a^b g(\gamma(t))\gamma'(t)\,dt$ over those pieces, here with $g(z)=z^i$.

## Depends on

- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the contour has the indicated initial and final points.
- [Closed upper half-plane](../../../geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/closed-upper-half-plane.md): apart from its endpoints the contour lies in the interior of this half-plane.
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the radial term in both determinations of the logarithm.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integration is with respect to the oriented real parameter interval.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): its logarithm agrees with the rotated determination in the open upper half-plane.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiate the exponential expression for the primitive on that determination.
- [Fundamental theorem of contour integration](../contour-integral-of-has-deriv-at.md): evaluate the primitive along each smooth piece and cancel the values at adjoining endpoints.

## Expansion

Attach the power-primitive identity for the rotated logarithm, $F(z)=\exp((1+i)L(z))/(1+i)$ with $F'(z)=\exp(iL(z))$, used in chapter 4, “Integrals of Functions with Branch Cuts,” Example 2.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 4, [“Integrals of Functions with Branch Cuts,” Example 2](https://complex-analysis.com/content/integrals_of_functions_with_branch_cuts.html#section2), the general upper-path assertion and the rotated-logarithm antiderivative evaluation following the semicircle calculation.
