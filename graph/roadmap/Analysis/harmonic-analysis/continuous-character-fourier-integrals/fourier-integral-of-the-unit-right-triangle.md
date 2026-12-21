# Fourier integral of the unit right triangle

Let $D=\{(x,y):0\le x\le1,\ 0\le y\le1-x\}$ in the plane and let $u$ be its indicator. Use the Fourier transform with phase $e^{-i(kx+\ell y)}$ and forward factor $(2\pi)^{-2}$. Then for real $k,\ell$,

$$\widehat u(k,\ell)=\frac{1}{4\pi^2}\int_0^1 e^{-ikx}\left(\int_0^{1-x}e^{-i\ell y}\,dy\right)dx.$$

For $\ell\ne0$ integration across the vertical slices gives

$$\widehat u(k,\ell)=\frac{i}{4\pi^2\ell}\left(e^{-i\ell}\int_0^1 e^{-i(k-\ell)x}\,dx-\int_0^1e^{-ikx}\,dx\right).$$

The original integral does not require excluding either axis or the diagonal $k=\ell$.

## Depends on

- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md): the indicator equals one on the triangle and vanishes elsewhere.
- [Fourier integral at an inverse continuous character](fourier-integral.md): take the inverse of the unitary character with angular frequencies $(k,\ell)$ and use the specified constant multiple of Lebesgue area.

## Proof depends on

- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): the measurable kernel has modulus bounded by the unit-square indicator, so the planar product integral equals its iterated integral. At each $0\le x\le1$ the vertical section is $[0,1-x]$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for $\ell\ne0$, evaluate the antiderivative $e^{-i\ell y}/(-i\ell)$ between $0$ and $1-x$, then factor the two terms in the outer integral.

## Related topics

- [Simplex integral for complex divided differences](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/multiple-point-asymptotics/simplex-integral-for-complex-divided-differences.md): the distinct-node identity also evaluates this triangle integral when $0,-ik,-i\ell$ are distinct.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=201), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.A, Example 5.2.A.5, p. 191, the triangle integral and the intermediate expression after integrating in the second coordinate. The normalization is Definition 5.2.A.1, p. 189, with $n=2$ and $\kappa=1$. The final simplified quotient is checked separately in the description.
