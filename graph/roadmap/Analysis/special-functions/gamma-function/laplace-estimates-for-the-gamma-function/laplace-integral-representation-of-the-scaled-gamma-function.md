# Laplace integral representation of the scaled gamma function

For $u>0$ set $\Phi(u)=u-1-\log u$. For every real $t>0$, the Euler gamma function has the representation

$$
\Gamma(t)=\left(\frac{t}{e}\right)^t\int_0^\infty e^{-t\Phi(u)}\,\frac{du}{u}.
$$

The integral is improper at zero and infinity; the two endpoint limits are taken separately.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the displayed integrals use the real parameter.
- [Real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the real logarithm is taken only at positive arguments.
- [Real power of a real number](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the bases of the real powers are positive.

## Proof depends on

- [Euler's gamma integral](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md): use the Euler integral with positive real argument and rate one.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): scale $x=tu$ in the positive integral.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=70), MAT 205A, revision of May 14, 2020, §17.4, proof of Theorem 39, substitution in the gamma integral and definition of the phase, printed pp. 67–68.
