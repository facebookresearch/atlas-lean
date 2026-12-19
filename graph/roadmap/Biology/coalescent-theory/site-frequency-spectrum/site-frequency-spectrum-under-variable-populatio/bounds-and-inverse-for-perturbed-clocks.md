# Bounds and inverse clocks for the two size histories

Let $g$ and $0<\varepsilon\le 1/2$ satisfy the conditions of the
[coalescent-time perturbation](coalescent-time-perturbation.md). For $i=1,2$, take
$h_1=1$, $h_2=1+\varepsilon g$ and $U_i(u)=\int_0^u h_i(v)\,dv$ on $[0,\infty)$.

Each $U_i$ is a strictly increasing bijection of $[0,\infty)$ onto itself. It is
bi-Lipschitz: for $0\le u\le v$,

$$
\tfrac12(v-u)\le U_i(v)-U_i(u)\le\tfrac32(v-u).
$$

With $R_i=U_i^{-1}$, the calendar-time size $\eta_i=h_i\circ R_i$ is measurable.
For every $u,s\ge 0$,

$$
\tfrac12\le h_i(u)\le\tfrac32,\qquad
\tfrac12\le\eta_i(s)\le\tfrac32.
$$

The inverse clock is the [cumulative coalescence intensity](cum-rate.md) of this history:

$$
R_i(s)=\int_0^s\frac{dt}{\eta_i(t)}\qquad(s\ge 0).
$$

## Depends on

- [Perturbing a constant population size in coalescent time](coalescent-time-perturbation.md)
- [The function $g$ with vanishing Laplace samples](bounded-function-nonzero-on-a-set-of-positive-me.md)
- [Cumulative coalescence intensity](cum-rate.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Pointwise product of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Pointwise sum of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/sum.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Measurability of nondecreasing functions](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/monotone-measurable.md)
- [Composition of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)

## Sources

- A. Bhaskar and Y. S. Song, [*Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*](https://arxiv.org/pdf/1309.5056v3), Annals of Statistics 42 (2014), §2.1, p. 5 of the arXiv v3 reprint, definition of $R_\eta$, eq. (2) and the inverse formula immediately following it. Their $S_{\widetilde\eta}$ is $U_i$ here.
- S. Myers, C. Fefferman and N. Patterson, [*Can one learn history from the allelic spectrum?*](https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/TPB_Myers_Allelic_Spectrum_2008_0.pdf), Theoretical Population Biology 73 (2008), §5, p. 346, the construction with $k=1+\alpha D$ and the inverse of its integral.
- For the numerical bounds in this normalization, not constants quoted from the papers: Mathlib, `abs_mul`, `mul_le_of_le_one_right` and `abs_le` for $\varepsilon g(u)$; [`intervalIntegral.integral_interval_sub_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1125-L1128) and [`intervalIntegral.integral_mono_on`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1424-L1438) with the two constant bounds on $[u,v]$.
- For the measurable change of variables in the intensity: Mathlib, `MeasureTheory.Measure.ext_of_Ioc`, `MeasureTheory.setIntegral_map` and `setIntegral_withDensity_eq_setIntegral_toReal_smul`, with clock $U_i$ and density $h_i$.
