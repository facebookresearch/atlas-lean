# Pointwise boundary recovery by Poisson convolution

Let $g:\mathbb R\to\mathbb R$ be bounded and continuous. For each $x\in\mathbb R$, the convolution with the normalized Poisson kernel recovers $g(x)$ as the height tends to zero from above:

$$\lim_{y\downarrow 0}\int_{\mathbb R} P_y(x-s)g(s)\,ds=g(x).$$

The integral is a Lebesgue integral in the boundary coordinate $s$.

## Depends on

- [Normalized Poisson kernel for the upper half-plane](half-plane-poisson-kernel.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [The half-plane Poisson kernel has unit mass](half-plane-poisson-kernel-unit-mass.md)

## Sources

- Victor Ivrii, Partial Differential Equations, University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026), §5.3.3, (5.3.19) and Remark 5.3.4, p. 200.
