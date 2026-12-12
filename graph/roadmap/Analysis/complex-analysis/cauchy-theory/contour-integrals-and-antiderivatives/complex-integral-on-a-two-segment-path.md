# A complex integral along a two-segment path

For real $x,y$, set $F(x+iy)=x^2+y+i xy$. Let $C$ go first from $0$ to $1$ along the real axis and then vertically from $1$ to $1+i$. The contour integral along these two oriented segments is

$$
\int_C F(z)\,dz
=\int_0^1 F(t)\,dt+\int_0^1 F(1+it)\,i\,dt
=-\frac16+\frac32 i.
$$

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the direction of traversal is part of the data.
- [Tri Hex Plane Coordinates](../../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): the two real coordinates of a complex number.
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): the path integral is displayed in terms of its ordinary parameter integral.

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): integration of the sum of polynomial terms on the unit interval.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): constant complex coefficients can be taken outside the integral.
- [Integral quadratic](../../../real-functions/integration/definite-integrals-of-elementary-functions/integral-quadratic.md): the coordinate integrals on the straight segments involve only constants, linear terms or quadratics.

## Expansion

Attach the additivity of the complex line integral under concatenation of these two oriented segments, used in the worked example in §4.2 (pp. 4.5–4.6).

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 4, §4.2](https://cain.math.gatech.edu/winter99/ch4.pdf#page=5), worked example comparing three contours: the path via $1$, printed pp. 4.5–4.6 (integrand and endpoints introduced on p. 4.3). The parameter integral is given in §4.2, p. 4.3; integration of real and imaginary components is specified in §4.1, p. 4.1.

## Related topics

- [A complex integral along a parabolic arc](complex-integral-on-a-parabolic-arc.md)
- [A complex integral along a diagonal segment](complex-integral-on-the-diagonal-segment.md)
