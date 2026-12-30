# Series for the gamma integral from zero to one

For $x>0$, take $x^{s-1}=\exp((s-1)\log x)$ with the real logarithm. If $\operatorname{Re}s>0$, then

$$
\int_0^1 e^{-x}x^{s-1}\,dx=\sum_{n=0}^\infty\frac{(-1)^n}{n!\,(s+n)}.
$$

The integral is the limit with lower endpoint $\varepsilon\downarrow0$; the sum is the limit of its ordinary partial sums.

## Depends on

- [Real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the logarithm used for powers of positive real integration variables.
- [A single-valued power for complex arguments](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/complex-powers-on-the-principal-branch/a-single-valued-power-for-complex-arguments.md)
- [The recursive factorial function](../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the truncated integrals are taken over oriented real intervals.

## Proof depends on

- [Power series of the exponential function](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Modulus of a complex power of a positive real](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/perron-s-formula/norm-cpow-of-real.md)
- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): integrability at zero of the real power that bounds the Taylor partial sums.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the limits in the lower endpoint and the partial sums.
- [Interval integral of a finite sum](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/interval-integral-of-a-finite-sum.md)
- [Continuous linear maps commute with interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md): multiplication by a complex constant.
- [Addition law for the complex exponential](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Natural powers of the complex exponential](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md)
- [Interval integral of a complex power](interval-integral-of-a-complex-power.md): endpoints $0,1$ and exponent $s+n-1$ for $n\ge0$.

## Sources

- Dan Romik, *Complex Analysis Lecture Notes* (not read; unverified), MAT 205A, 14 May 2020, §14, proof of Theorem 31(5), printed p. 42. The termwise calculation and the resulting series for the lower integral are displayed; justification of the sum–integral interchange is posed as an exercise in the sentence immediately following the calculation.

## Related topics

- [Lower Gamma](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/truncated-gamma-mixtures/lower-gamma.md): the incomplete gamma integral with a real shape parameter.
