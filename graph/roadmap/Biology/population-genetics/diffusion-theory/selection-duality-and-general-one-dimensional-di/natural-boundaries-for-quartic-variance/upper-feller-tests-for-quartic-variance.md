# Upper Feller tests for zero drift and variance $x^2(1-x)^2$

Take $b(x)=0$ and $a(x)=x^2(1-x)^2$ on $(0,1)$, with $c=1/2$.
The [scale density](../scale-density.md) is $\psi(x)=1$. By definitional
unfolding, Sezer's speed density is $w(x)=1/(a(x)\psi(x))=1/[x^2(1-x)^2]$,
whereas the [canonical speed density](../../scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
uses $2/(a(x)\psi(x))$.

At $1$ the two iterated integrals diverge:

$$
\int_c^1 \left(\int_y^1 dz\right)w(y)\,dy=+\infty,
\qquad
\int_c^1 \left(\int_y^1 w(z)\,dz\right)dy=+\infty.
$$

All integrals are nonnegative Lebesgue integrals in $[0,\infty]$ over
open intervals.

## Depends on

- [Scale density](../scale-density.md)
- [Canonical speed density](../../scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Monotonicity of the nonnegative integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Integral of a constant on a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Lebesgue measure of an open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md)

## Sources

- S. O. Sezer, [*On the Wiener disorder problem*](https://arxiv.org/pdf/1010.4617v1),
  *The Annals of Applied Probability* 20 (2010), electronic reprint, §3,
  (3.2) and §3.1, pp. 8–9, generator after (3.6), scale and speed measures
  and (3.8), specialized to $\mu=1$ and $c=1/2$.
