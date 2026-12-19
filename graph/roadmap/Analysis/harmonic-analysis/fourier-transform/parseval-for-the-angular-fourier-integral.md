# Parseval equality for the angular Fourier integral on L¹ ∩ L²

Let $f:\mathbb R\to\mathbb C$ be Lebesgue integrable and square integrable. Use angular frequency with no prefactor, so that for every $\omega\in\mathbb R$ the Fourier integral is

$$
I_f(\omega)=\int_{\mathbb R}f(t)e^{-i\omega t}\,dt.
$$

Then $I_f$ is square integrable for Lebesgue measure in the frequency variable and

$$
\frac{1}{2\pi}\int_{\mathbb R}|I_f(\omega)|^2\,d\omega
=\int_{\mathbb R}|f(t)|^2\,dt.
$$

## Depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): complex functions modulo equality almost everywhere.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): for each $\omega$ use the character $t\mapsto e^{i\omega t}$ on the additive real line.

## Proof depends on

- [Integrable domain unchanged by the inverse-character kernel](../continuous-character-fourier-integrals/fourier-integral-convergent-iff.md): absolute convergence at each frequency.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): with exponents $2,2$ to bound the autocorrelation uniformly.
- [Convolution of two square-integrable functions is continuous and vanishes at infinity](continuous-and-tendsto-cocompact-convolu.md): continuity at zero for the convolution with $t\mapsto\overline{f(-t)}$.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): integrability of the autocorrelation from that of the two factors.
- [Convolution theorem](convolution-theorem.md): the Fourier integral of the autocorrelation is $|I_f|^2$.
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md): evaluate the cycle-frequency formula at $w=\omega/(2\pi)$ for the angular kernel.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchange the two integrals with Gaussian damping present.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): reflection, translation and positive dilation on the line.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): first use $|f|$ to get continuity in frequency, then use the uniform bound on the autocorrelation for the spatial limit.
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): $I_f$ is measurable, so the nonnegative damped squares are measurable.
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): remove the damping on the nonnegative frequency side without assuming square integrability of the transform.

## Expansion

For $c(u)=\int f(t)\overline{f(t-u)}\,dt$, use Cauchy–Schwarz and convolution continuity to get $|c(u)|\le\|f\|_2^2$ and continuity at zero. Check $\|c\|_1\le\|f\|_1^2$ by Tonelli and $I_c=|I_f|^2$ by convolution with conjugate reflection. Establish continuity and measurability of $I_f$ by dominated convergence with majorant $|f|$.

For $a>0$ set $K(v)=\pi^{-1/2}e^{-v^2}$. Establish the damped pairing

$$
\frac1{2\pi}\int e^{-a^2\omega^2/4}|I_f(\omega)|^2\,d\omega
=\int c(u)a^{-1}K(u/a)\,du=\int c(av)K(v)\,dv.
$$

Insert the integral for $I_c$ and apply Fubini with integrable majorant $|c(u)|e^{-a^2\omega^2/4}$. Evaluate the inner Gaussian integral directly, without inversion or any assumption that $I_c$ is integrable. For $a=1/n$, $n\ge1$, prove convergence on the right to $c(0)=\|f\|_2^2$ using the majorant $\|f\|_2^2 K$ and unit mass of $K$. On the left apply monotone convergence in the extended nonnegative reals to the damped squares increasing to $|I_f|^2$. Deduce finiteness and equality together from the finite spatial limit.

## Sources

- Martin Vetterli, Jelena Kovačević and Vivek K. Goyal, *Foundations of Signal Processing*, Cambridge University Press, free version 1.1 (May 2014), [§4.4.1, Definition 4.10, (4.40a), p. 360](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=351) for the angular convention, [§4.4.2, p. 361 and footnote 83](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=352) for existence and continuity of the integral on $L^1$, and [§4.4.3, Table 4.1, p. 366](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=357), [(4.66) and (4.68), pp. 369–370](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=360) and [the Parseval equality (4.71a) and the paragraph after (4.71b), p. 371](https://www.fourierandwavelets.org/FSP_v1.1_2014.pdf#page=362) for the energy identity on the intersection. The Gaussian argument is an alternative proof route.
