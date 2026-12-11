# A complex integral along a diagonal segment

For real $x,y$, set $F(x+iy)=x^2+y+i xy$. Traverse the straight segment from $0$ to $1+i$ by $\gamma(t)=(1+i)t$, $0\le t\le1$. Its contour integral is

$$
\int_\gamma F(z)\,dz
=\int_0^1 F((1+i)t)(1+i)\,dt
=\frac12+\frac76 i.
$$

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the direction of traversal is part of the data.
- [Tri Hex Plane Coordinates](../../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): the two real coordinates of a complex number.
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): the path integral is displayed in terms of its ordinary parameter integral.

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): integration of the sum of polynomial terms on the unit interval.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): constant complex coefficients can be taken outside the integral.
- [Integral quadratic](../../../real-functions/integration/definite-integrals-of-elementary-functions/integral-quadratic.md): the coordinate integrals on the straight segments involve only constants, linear terms or quadratics.

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 4, §4.2](https://cain.math.gatech.edu/winter99/ch4.pdf#page=4), worked example comparing three contours: the straight path, printed pp. 4.4–4.5 (integrand and endpoints introduced on p. 4.3). The parameter integral is given in §4.2, p. 4.3; integration of real and imaginary components is specified in §4.1, p. 4.1.

## Related topics

- [A complex integral along a parabolic arc](complex-integral-on-a-parabolic-arc.md)
- [A complex integral along a two-segment path](complex-integral-on-a-two-segment-path.md)
