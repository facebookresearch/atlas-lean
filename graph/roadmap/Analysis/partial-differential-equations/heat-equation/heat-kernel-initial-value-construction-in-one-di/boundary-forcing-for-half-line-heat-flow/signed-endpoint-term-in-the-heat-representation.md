# Signed endpoint term in the heat representation

Let $u$ be a classical solution of $u_t=ku_{xx}$ on the positive half-line, in the sub-Gaussian growth class, with initial temperature $g$ and continuous temperature and derivative traces at the left endpoint. For either reflected kernel $G$ and $x,t>0$,

$$u(x,t)=\int_0^\infty G(x,y,t)g(y)\,dy+k\int_0^t\!\big[\partial_yG(x,0,t-\tau)u(0,\tau)-G(x,0,t-\tau)u_x(0,\tau)\big]d\tau.$$

The kernel derivative is in the source coordinate at $y=0$, not in the observation coordinate. Each kernel makes one of the two boundary terms vanish.

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md)
- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): use the product derivatives on truncated intervals before taking the endpoint limits.
- [Product rule in integral form](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): integrate once in time and twice in the source position on truncated intervals. The time derivative of $G(x,y,t-\tau)$ has the backward sign. At the lower spatial endpoint this leaves $k(G_yu-Gu_y)$.
- [First spatial derivative of the heat kernel](../../one-dimensional-heat-kernel-derivatives-and-domi/heat-kernel-dx.md) and [Integrability of Gaussian moments of bounded data](../../../../real-functions/integration/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md): use Gaussian bounds also for the kernel derivative after applying a spatial cutoff. The growth condition bounds $u$, not its derivative at infinity.

## Expansion

Justify the spatial cutoff limit without a growth assumption on $u_x$, and the terminal Gaussian limit for the moving time slice $u(\cdot,t-\varepsilon)$, in the Green identity (3.2.13), pp. 108–109.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=118), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.2, boundary integration leading to (3.2.13), p. 108; (3.2.14)–(3.2.15) and Remark 3.2.1(d), p. 109.
