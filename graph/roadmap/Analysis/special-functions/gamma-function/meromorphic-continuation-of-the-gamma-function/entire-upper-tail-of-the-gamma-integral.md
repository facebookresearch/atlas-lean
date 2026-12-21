# The upper tail of the gamma integral is entire

For $x>0$, take $x^{s-1}=\exp((s-1)\log x)$ with the real logarithm. For every $s\in\mathbb C$ the limit

$$
H(s)=\lim_{R\to\infty}\int_1^R e^{-x}x^{s-1}\,dx
$$

exists. The function $H:\mathbb C\to\mathbb C$ is entire.

## Depends on

- [Real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the logarithm used for powers of positive real integration variables.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the truncated integrals are taken over oriented real intervals.
- [Entire functions](../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md): complex differentiability for every value of the parameter.

## Proof depends on

- [Modulus of a complex power of a positive real](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/perron-s-formula/norm-cpow-of-real.md): the modulus of the power depends only on the real part of the parameter.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiation in a complex parameter under a local integrable bound.

## Expansion

Attach the local integrable exponential majorants for the tail integrand and its parameter derivative that justify the all-parameter assertion in §14, proof of Theorem 31, p. 42.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=45), MAT 205A, revision of May 14, 2020, §14, proof of Theorem 31, paragraph following the split at $1$, printed p. 42.

## Related topics

- [Upper incomplete gamma function](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/incomplete-gamma-tail/upper-incomplete-gamma.md): the incomplete gamma integral with a real shape parameter.
