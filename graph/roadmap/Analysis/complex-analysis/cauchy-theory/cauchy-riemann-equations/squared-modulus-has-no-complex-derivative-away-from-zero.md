# The squared modulus has no complex derivative away from zero

Let $m:\mathbb C\to\mathbb C$ be given by $m(x+iy)=x^2+y^2$ for real $x,y$; its values lie on the real axis. For each $z_0\ne0$, $m$ has no complex derivative at $z_0$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar field for the derivative is $\mathbb C$.
- [Tri Hex Plane Coordinates](../../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): the real and imaginary coordinates of the input and output.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the complex norm is the modulus.

## Proof depends on

- [Partial derivative as the derivative of a coordinate slice](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-spec.md): the real parameter along each coordinate slice is $s$; in Cain’s complex quotient the divisor is $s$ on the horizontal slice and $is$ on the vertical slice.

## Expansion

Attach the restriction of a single complex difference-quotient limit to $h=s$ and $h=is$ for real $s\to0$, and the agreement those two limits would require in Cain’s second example (§2.2, p. 2.7).

## Sources

- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 2](https://cain.math.gatech.edu/winter99/ch2.pdf#page=7), §2.2, second worked example on printed p. 2.7, comparing real and purely imaginary increments.
- The same author, [chapter 1, §1.2](https://cain.math.gatech.edu/winter99/ch1.pdf#page=4), printed p. 1.4, for the identification of the squared modulus with the product of a complex number and its conjugate.

## Related topics

- [Strict derivative of the squared norm](../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): over the real scalars the squared norm has a derivative, which is a different assertion.
