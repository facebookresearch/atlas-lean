# Lower half-plane decay for a one-sided exponential tail

Let $u:\mathbb R\to\mathbb C$ be Lebesgue measurable, and fix real rates $a<b$ and a constant $C>0$ such that $|u(x)|\le Ce^{-ax}$ for $x\le0$ and $|u(x)|\le Ce^{-bx}$ for $x\ge0$. Use the transform $F(z)=(2\pi)^{-1}\int_{\mathbb R}u(x)e^{-ixz}\,dx$. If also $u(x)=0$ for $x\le0$, the same integral converges absolutely and is holomorphic on $\operatorname{Im}z<a$. For every $\varepsilon>0$, $F(z)\to0$ as $|z|\to\infty$ subject to $\operatorname{Im}z\le a-\varepsilon$. This includes escape to large negative imaginary part, not only escape in the real direction.

## Depends on

- [Fourier–Laplace transform](../fourier-laplace.md): the linked convention has $e^{-2\pi i xw}$ and no prefactor. Wherever the integral converges, take $w=z/(2\pi)$ and divide its value by $2\pi$.
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Measurable function](../../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): use the Lebesgue σ-algebra on the real line and the Borel σ-algebra on the complex plane.
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the exponential envelope makes the complex integral absolutely convergent in the stated region; a default value outside the integrable case is not a boundary value.

## Proof depends on

- [Holomorphy and decay between two exponential tail rates](holomorphy-and-decay-between-two-exponential-tail-rates.md): on the zero left tail one may use any smaller left rate. This puts any fixed compact height band below the stated threshold inside a strip to which the first result applies.
- [Norm of an integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): for $\eta<a$ the one-sided integral satisfies $|F(z)|\le C/(2\pi(b-\eta))$. It tends to zero uniformly in the real part as $\eta\to-\infty$; the compact band left over is covered by substrip decay.
- [Upper-half-plane analyticity of a causal linear susceptibility](../../../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/causal-linear-susceptibility-analyticity.md): directly, the real and imaginary parts of $g(t)=u(t)e^{at}$ on the positive ray are causal $L^1\cap L^2$ inputs after zero extension. The response at $-z+ia$, divided by $2\pi$ and recombined by linearity, gives the stated lower-half-plane decay.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=202), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, introduction (b), (5.2.B.3) with (5.2.B.1)–(5.2.B.2), pp. 191–192. This is the stated sufficient half-plane, not a maximal domain of extension. Ivrii states the half-plane convergence, holomorphy and decay. The bound used above far down the half-plane is an independent estimate, not a quantitative rate attributed to the text.
