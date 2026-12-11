# Logarithmic potential for inward Neumann data

Let $h:\mathbb R\to\mathbb R$ be continuous and rapidly decreasing, meaning that $(1+|x|)^N|h(x)|$ is bounded for every integer $N\ge0$. Suppose $\int_{\mathbb R}h=0$. A harmonic solution with inward derivative $h$ on $y=0$ is, for $y>0$,

$$u(x,y)=C+\frac1{2\pi}\int_{\mathbb R}h(s)\log\!\big((x-s)^2+y^2\big)\,ds,\qquad C\in\mathbb R.$$

Its vertical derivative tends to $h(x)$ at the boundary from above. The logarithm is of the squared distance, and the positive sign corresponds to $u_y=h$, not to $-u_y=h$.

## Depends on

- [Inward Robin data and tangential frequency](inward-robin-data-and-tangential-frequency.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Zero-frequency condition for inward Neumann data](zero-frequency-condition-for-inward-neumann-data.md)
- [The logarithm of the norm is harmonic on the punctured plane](../../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md): for fixed boundary source $s$, the log of squared distance is twice the translated logarithm of the norm.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): away from the boundary differentiate the integral in height to obtain the Poisson convolution.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): after scaling the Poisson kernel, continuity and boundedness of $h$ permit passage to its boundary value.

## Expansion

Attach inversion of the exponentially decaying height-derivative multiplier as the normalized half-plane Poisson kernel and its continuous-data boundary limit in (5.3.19) and (5.3.25), pp. 200–201.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=211), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.4, (5.3.24)–(5.3.25) and Remark 5.3.5(a)–(b), pp. 201–202; §5.3.3, (5.3.19) and Remark 5.3.4, p. 200.
