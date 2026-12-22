# Integral of an exponential quotient around two singularities

Let $C$ be any simple closed, piecewise smooth contour that is traversed once with its bounded interior on the left, encloses $i$ and $-i$, and leaves $0$ in the unbounded component of its complement; none of these three points lies on $C$. For every such contour,

$$
\oint_C \frac{e^z}{z^2(z^2+1)}\,dz=-2\pi i\sin(1).
$$

## Depends on

- [Complex sine](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md): $\sin(1)$ in the value.
- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): specifies the exponential and its expansion at the origin.
- [Jordan curves in the plane](../../../../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md): the trace is a simple closed curve.
- [The inside of a set](../../../../../../Topology/general-topology/bounded-components-of-the-complement/inside.md): the specified bounded component fixes which singularities are enclosed.
- [Path in a topological space](../../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): direction of traversal.
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): regularity on the smooth pieces.
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): on each smooth piece, integrate the integrand times the velocity over the oriented parameter interval.

## Proof depends on

- [Residues of an exponential quotient at the two roots of $z^2+1$](residues-at-the-imaginary-units-of-an-exponential-quotient.md): the two enclosed residues.
- [Residue theorem for a simple closed curve](../../residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): the integral is determined by the sum over the enclosed singularities.

## Sources

- George Cain, [*Complex Analysis*, §10.2, pp. 10.5–10.6](https://cain.math.gatech.edu/winter99/ch10.pdf#page=5) evaluates the integral on the particular pictured contour. The assertion here for every positive simple closed, piecewise smooth contour enclosing the same two poles and excluding zero is the specialization of Cain’s [general residue theorem, §10.1, pp. 10.2–10.3](https://cain.math.gatech.edu/winter99/ch10.pdf#page=2) to those residues, not the scope of the worked example alone.
- The same author, [chapter 4, §§4.1–4.2](https://cain.math.gatech.edu/winter99/ch4.pdf#page=2), printed pp. 4.2–4.3, for the oriented contour integral.
- The same author, [chapter 3, §3.3](https://cain.math.gatech.edu/winter99/ch3.pdf#page=4), printed pp. 3.4–3.5, for sine at a real argument in terms of complex exponential values.
