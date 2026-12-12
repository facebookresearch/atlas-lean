# A complex integral along a parabolic arc

For real $x,y$, set $F(x+iy)=x^2+y+i xy$. Traverse the parabola from $0$ to $1+i$ by $\gamma(t)=t+it^2$, $0\le t\le1$. Its contour integral is

$$
\int_\gamma F(z)\,dz
=\int_0^1 F(t+it^2)(1+2it)\,dt
=\frac{4}{15}+\frac54 i.
$$

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the direction of traversal is part of the data.
- [Tri Hex Plane Coordinates](../../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): the two real coordinates of a complex number.
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md): the path integral is displayed in terms of its ordinary parameter integral.

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): integration of the sum of polynomial terms on the unit interval.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): constant complex coefficients can be taken outside the integral.
- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): the real monomial integrals on the unit interval.

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 4, §4.2](https://cain.math.gatech.edu/winter99/ch4.pdf#page=3), worked example comparing three contours: the parabolic path, printed pp. 4.3–4.4. The parameter integral is given in §4.2, p. 4.3; integration of real and imaginary components is specified in §4.1, p. 4.1.

## Related topics

- [A complex integral along a diagonal segment](complex-integral-on-the-diagonal-segment.md)
- [A complex integral along a two-segment path](complex-integral-on-a-two-segment-path.md)
