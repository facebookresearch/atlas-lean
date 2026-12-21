# Exponential integral for the modified Bessel function

For real $\nu\ge 0$ and $x>0$ the modified Bessel function of the first kind has the representation

$$
I_\nu(x)=\frac{(x/2)^\nu}{\sqrt{\pi}\,\Gamma(\nu+1/2)}
\int_{-1}^{1} (1-t^2)^{\nu-1/2} e^{xt}\,dt .
$$

Here $\Gamma$ is Euler's gamma function. The integral is improper at both ends when $0\le\nu<1/2$.

## Depends on

- [Modified Bessel series for nonnegative real order](modified-bessel-i-real-orders.md)
- [The Bessel-type integral](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/hyperbolicity-of-jensen-polynomials/bessel-int.md)

## Proof depends on

- [The beta integral in terms of the gamma function](../../gamma-function/gamma-beta-relation.md)
- [Recurrence of the gamma function](../../gamma-function/gamma-function-recurrence.md)
- [Gamma integral](../../gamma-function/a-gamma-integral-with-a-power-in-the-exponential/evaluating-a-generalised-exponential-moment.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- [F. W. J. Olver and L. C. Maximon, *Bessel Functions*, NIST Digital Library of Mathematical Functions, ch. 10, version 1.2.9 (2026-12-15), §10.32(i), (10.32.2), positive exponential][olverMaximonDLMF102026v129].

[olverMaximonDLMF102026v129]: https://dlmf.nist.gov/10
