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
- [Principal logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md): on the open path the argument lies in $(0,\pi)$, away from the cut.
- [Branch of the complex logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-of-the-complex-logarithm.md): the continuation uses a different cut.
- [Complex exponential in real coordinates](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): the exponential defines the chosen power.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): its logarithm agrees with the rotated determination in the open upper half-plane.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiate the exponential expression for the primitive on that determination.
- [Derivative of a power on a logarithm branch](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/branches-of-complex-powers-and-exponentials/derivative-of-a-power-on-a-logarithm-branch.md): with $a=1+i$, the function $F(z)=\exp((1+i)L(z))/(1+i)$ has derivative $\exp(iL(z))$.
- [Primitive of a function on a plane region](../primitive-on-a-plane-region.md): use $F$ on the plane cut along the nonpositive imaginary axis.
- [Fundamental theorem of contour integration](../contour-integral-of-has-deriv-at.md): evaluate the primitive along each smooth piece and cancel the values at adjoining endpoints.
- [Addition law for the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): evaluate at $L(1)=0$ and $L(-1)=i\pi$.

## Expansion

Justify the change of cut at the initial point. Show that $L(z)=\operatorname{Log}(-iz)+i\pi/2$ is a logarithm branch on $\mathbb C\setminus\{-it:t\ge0\}$, agrees with the principal logarithm on the open upper half-plane, and takes the stated endpoint values. The power rule then applies on a single open set containing the whole contour.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 4, [“Integrals of Functions with Branch Cuts,” Example 2](https://complex-analysis.com/content/integrals_of_functions_with_branch_cuts.html#section2), the general upper-path assertion and the rotated-logarithm antiderivative evaluation following the semicircle calculation.
- Jeremy Orloff, [*Complex Variables with Applications*, Topic 2: Analytic Functions](https://ocw.mit.edu/courses/18-04-complex-variables-with-applications-spring-2018/330e301bd727c7bdaa679cf44cb75fe3_MIT18_04S18_topic2.pdf), MIT OpenCourseWare, 18.04, Spring 2018, §2.9, items 10–11, pp. 14–15, for the derivative on the chosen branch.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (5 November 2026), §4.1, pp. 91–93, for the slit plane and logarithm branches, and §3.2, Theorem 3.2.3, p. 61, for integration of a continuous function with a primitive along a piecewise $C^1$ path.
- Mathlib, [`HasDerivAt.div_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L496-L498), for division by the constant $1+i$.
