# Gaussian integral under an imaginary shift

For every real $k$, translating the argument of the standard Gaussian by $ik$ leaves the following complex integral over the real axis unchanged:

$$
 \frac{1}{\sqrt{2\pi}}\int_{\mathbb R}\exp\!\left(-\frac{(x+ik)^2}{2}\right)\,dx=1.
$$

## Depends on

- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative in $k$ of the integrand is $i$ times its derivative in $x$.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiate with respect to the imaginary shift.
- [Integrability of Gaussian moments of bounded data](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md): The linked moments justify integrability of a local majorant for differentiation; (11.25) uses differentiation under the integral without specifying a majorant.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): Apply the formula on finite intervals and pass to infinity using integrability and the two vanishing Gaussian boundary values.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): apply constancy to the real and imaginary parts.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): evaluate the shift-independent integral at $k=0$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=17), §11.5, proof of Proposition 11.26, equation (11.25), printed p. 303.
