# How far a Gaussian heat profile can be continued back to a finite measure

For $s>0$ write $H_s(x)=(4\pi s)^{-1/2}e^{-x^2/(4s)}$ for the mass-one heat kernel on the line. Fix $t,\tau>0$, $m\in\mathbb R$ and a nonzero complex amplitude $c$. Among all finite complex Borel measures $\eta$, the backward problem

$$
(H_t*\eta)(x)=cH_\tau(x-m)
$$

has the following complete classification:

- If $t<\tau$, the only initial measure has density $cH_{\tau-t}(x-m)$.
- If $t=\tau$, the only initial measure is $c\delta_m$; no $L^1$ density works.
- If $t>\tau$, no finite measure works, even if sign changes are permitted.

In particular the unique integrable solution of Ivrii’s equation

$$
e^{-x^2/2}=\frac1{\sqrt{6\pi}}\int_{\mathbb R}e^{-2(x-y)^2}u(y)\,dy
$$

is $u(y)=4e^{-2y^2/3}$ up to equality almost everywhere.

## Depends on

- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md): the elapsed time is normalized for $u_t=u_{xx}$. Convolution with a measure means integrating $H_t(x-y)$ against $\eta(y)$.
- [Integral pairing of a bounded measurable function and complex measure](../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md): the Fourier transform of the initial measure at $\xi$ is $\widehat\eta(\xi)=\int e^{-iy\xi}\,d\eta(y)$. Its modulus is bounded by the total variation $|\eta|(\mathbb R)$, independently of $\xi$.

## Proof depends on

- [Char Fun eq of is Gaussian](../../../Probability/distributions/continuous/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md): the real Gaussian with mean $m$ and variance $2s$ has angular Fourier transform $e^{-im\xi-s\xi^2}$ in the negative-phase convention. Fubini applies to the convolution since $\int\int H_t(x-y)\,dx\,d|\eta|(y)=|\eta|(\mathbb R)$. Taking transforms and dividing by the nonvanishing $e^{-t\xi^2}$ forces $\widehat\eta(\xi)=c e^{-im\xi}e^{-(\tau-t)\xi^2}$. This is bounded only for $t\le\tau$.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../harmonic-analysis/time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): the two transforms for $t\le\tau$ identify the unique initial measure. Indeed, if a finite measure has zero transform, integrate a compactly supported smooth test function against it using the inverse Fourier integral of the test function. The latter transform is rapidly decreasing and integrable, so Fubini gives zero. Such tests determine a finite Borel measure on the line (by uniform approximation of compactly supported continuous functions and regularity). At $t=\tau$ the transform is that of the point mass, which is not absolutely continuous.
- [Heat Solution semigroup of exp growth](heat-solution-semigroup-of-exp-growth.md): convolution of the proposed Gaussian with the heat kernel adds the times; convolution with $\delta_m$ translates the kernel. These verify existence pointwise. For the printed equation the right-hand kernel is $H_{1/8}/\sqrt{12}$, and the output is $\sqrt{2\pi}H_{1/2}$. Thus the input is $\sqrt{24\pi}H_{3/8}$, giving the stated function.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The Gaussian convolution inversion is posed as an exercise in the Problems to §5.3, Problem 10(d), printed p. 208; §5.3.1, (5.3.1)–(5.3.5), p. 198, gives the heat Fourier multiplier. The finite-measure classification, including the critical point mass and the no-solution regime, is a deduction under the stated finite-total-variation hypothesis.
