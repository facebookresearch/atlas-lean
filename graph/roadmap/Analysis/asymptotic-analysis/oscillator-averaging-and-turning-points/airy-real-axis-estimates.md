# Real-axis estimates for the Airy functions

Write $A=\operatorname{Ai}$ and $B=\operatorname{Bi}$ for the real solutions of $Y''(s)=sY(s)$ normalised by

$$
\begin{aligned}
A(0)&=\frac{3^{-2/3}}{\Gamma(2/3)}, & A'(0)&=-\frac{3^{-1/3}}{\Gamma(1/3)},\\
B(0)&=\frac{3^{-1/6}}{\Gamma(2/3)}, & B'(0)&=\frac{3^{1/6}}{\Gamma(1/3)},
\end{aligned}
$$

where $\Gamma$ denotes Euler's gamma function. For real $x>0$ put $\zeta=2x^{3/2}/3$ and $\theta=\zeta-\pi/4$. Olver's expansions on the two real rays give, as $x\to+\infty$,

$$
\begin{aligned}
2\sqrt{\pi}\,x^{1/4}e^{\zeta} A(x)&=1+O(\zeta^{-1}),\\
\sqrt{\pi}\,x^{1/4}e^{-\zeta} B(x)&=1+O(\zeta^{-1}),\\
\sqrt{\pi}\,x^{1/4} A(-x)&=\cos\theta+O(\zeta^{-1}),\\
\sqrt{\pi}\,x^{1/4} B(-x)&=-\sin\theta+O(\zeta^{-1}).
\end{aligned}
$$

The last two errors are additive, including where the displayed trigonometric term vanishes.

## Depends on

- [Airy’s ordinary differential equation](../../special-functions/airy-equation-at-zero/airy-equation.md)
- [Big O](../big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Fundamental theorem for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): recover each smooth factor from its derivative on finite truncations of the half-line.
- [Product rule in integral form](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): integrate by parts in the exponential and sine integrals for $B(-x)$, retaining both boundary terms at zero.
- [Stationary phase expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md): localise at the nondegenerate saddle in the oscillatory integrals for negative arguments.
- [Non-stationary phase estimate](../../distributions/oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md): compactly supported pieces away from the saddle and the integration endpoints.
- [Gaussian integral](../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): the leading Gaussian terms on the positive ray.
- [Exponential moments](../../special-functions/gamma-function/a-gamma-integral-with-a-power-in-the-exponential/evaluating-a-generalised-exponential-moment.md): Gaussian moments in the error estimate.

## Sources

- F. W. J. Olver, *NIST Digital Library of Mathematical Functions*, version 1.2.9 (15 December 2026), [§9.2(i)–(ii)](https://dlmf.nist.gov/9.2), (9.2.1)–(9.2.6), and [§9.7(i)–(iii)](https://dlmf.nist.gov/9.7), (9.7.1)–(9.7.2), (9.7.5), (9.7.7), (9.7.9), (9.7.11) and the real remainder rules before (9.7.15). Only the leading terms are retained. For the integral representations see [§9.5](https://dlmf.nist.gov/9.5), (9.5.1), (9.5.3) and (9.5.7).
