# Lower Feller tests for zero drift and variance $x^2(1-x)^2$

Take $b(x)=0$ and $a(x)=x^2(1-x)^2$ on $(0,1)$, with $c=1/2$.
The [scale density](../scale-density.md) is $\psi(x)=1$. By definitional
unfolding, Sezer's speed density is $w(x)=1/(a(x)\psi(x))=1/[x^2(1-x)^2]$,
whereas the [canonical speed density](../../scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
uses $2/(a(x)\psi(x))$.

At $0$ the two iterated integrals diverge:

$$
\int_0^c \left(\int_0^u dq\right)w(u)\,du=+\infty,
\qquad
\int_0^c \left(\int_0^u w(q)\,dq\right)du=+\infty.
$$

All integrals are nonnegative Lebesgue integrals in $[0,\infty]$ over
open intervals.

## Depends on

- [Scale density](../scale-density.md)
- [Canonical speed density](../../scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Upper Feller tests for zero drift and variance $x^2(1-x)^2$](upper-feller-tests-for-quartic-variance.md)
- [Invariance of the lower integral under reflection](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-left-eq-self.md)

## Sources

- S. O. Sezer, [*On the Wiener disorder problem*](https://arxiv.org/pdf/1010.4617v1),
  *The Annals of Applied Probability* 20 (2010), electronic reprint, §3,
  (3.2) and §3.1, p. 9, scale and speed measures and the two changes of
  variables between (3.8) and Remark 3.2, with $\mu=1$ and $c=1/2$.
