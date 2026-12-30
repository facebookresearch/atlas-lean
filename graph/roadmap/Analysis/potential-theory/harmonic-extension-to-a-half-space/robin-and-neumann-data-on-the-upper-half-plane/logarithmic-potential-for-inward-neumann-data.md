# Logarithmic potential for inward Neumann data

Let $h:\mathbb R\to\mathbb R$ be continuous and rapidly decreasing, meaning that $(1+|x|)^N|h(x)|$ is bounded for every integer $N\ge0$. Suppose $\int_{\mathbb R}h=0$. A harmonic solution with inward derivative $h$ on $y=0$ is, for $y>0$,

$$u(x,y)=C+\frac1{2\pi}\int_{\mathbb R}h(s)\log\!\big((x-s)^2+y^2\big)\,ds,\qquad C\in\mathbb R.$$

Its vertical derivative tends to $h(x)$ at the boundary from above. The logarithm is of the squared distance, and the positive sign corresponds to $u_y=h$, not to $-u_y=h$.

## Depends on

- [Inward Robin data and tangential frequency](inward-robin-data-and-tangential-frequency.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on


- [Zero-frequency condition for inward Neumann data](zero-frequency-condition-for-inward-neumann-data.md): Ivrii imposes (5.3.24) in the zero-flux construction; it is not needed merely for the logarithmic integral to exist for rapidly decreasing data.
- [Normalized Poisson kernel for the upper half-plane](half-plane-poisson-kernel.md)
- [Pointwise boundary recovery by Poisson convolution](half-plane-poisson-boundary-limit.md)

## Expansion

Attach the evaluation of the raw inverse Fourier integral for $y>0$ and $x\in\mathbb R$ in the convention of Definition 5.1.1(b):

$$\int_{\mathbb R}e^{-y|\xi|}e^{ix\xi}\,d\xi=\frac{2y}{x^2+y^2}.$$

Section 5.3.3 states this identity immediately before (5.3.19), p. 200, without carrying out the calculation. The raw inverse has no prefactor; the factor $1/(2\pi)$ belongs to the convolution normalization.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=211), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.4, (5.3.24)–(5.3.25) and Remark 5.3.5(a)–(b), pp. 201–202; §5.3.3, (5.3.19) and Remark 5.3.4, p. 200. With Definition 5.1.1, pp. 177–178, the raw inverse in §5.3.3 is $2y/(x^2+y^2)$; the kernel integrated in height in §5.3.4 is the normalized convolution kernel of (5.3.19). The latter gives the coefficient in (5.3.25).
