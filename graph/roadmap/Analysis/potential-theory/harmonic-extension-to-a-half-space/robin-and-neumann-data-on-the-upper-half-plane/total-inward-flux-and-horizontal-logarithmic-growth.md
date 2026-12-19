# Total inward flux and horizontal logarithmic growth

For continuous rapidly decreasing $h$, consider the logarithmic potential

$$u(x,y)=C+\frac1{2\pi}\int_{\mathbb R}h(s)\log\!\big((x-s)^2+y^2\big)\,ds$$

without assuming its flux $Q=\int_{\mathbb R}h(s)\,ds$ is zero. At each fixed $y>0$, the logarithmically growing term as $|x|\to\infty$ is

$$\frac{Q}{2\pi}\log(x^2+y^2).$$

It vanishes exactly when $Q=0$. Thus even a datum that is zero outside a bounded interval may produce logarithmic growth when it has nonzero flux.

## Depends on

- [Inward Robin data and tangential frequency](inward-robin-data-and-tangential-frequency.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Pointwise far-field comparison of logarithmic kernels](pointwise-far-field-comparison-of-logarithmic-kernels.md)

## Expansion

The pointwise kernel comparison accounts for each fixed integration point. To justify the far-field formula for rapidly decreasing data, control the integrated logarithmic remainder as $|x|\to\infty$ at fixed height, including the contribution from integration points that move with $x$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.4, Remark 5.3.5(b), p. 202, applied to the integral (5.3.25), p. 201; zero-flux condition (5.3.24). The comparison and coefficient are Ivrii’s; the continuous, rapidly decreasing class here is a sufficient setting for the integral.
