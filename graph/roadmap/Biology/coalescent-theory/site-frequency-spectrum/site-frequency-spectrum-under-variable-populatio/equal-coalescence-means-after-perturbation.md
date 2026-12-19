# Perturbation leaves every first-coalescence mean unchanged

Let $g$ and $0<\varepsilon\le 1/2$ satisfy the conditions of the
[coalescent-time perturbation](coalescent-time-perturbation.md). Put $h_1=1$ and
$h_2=1+\varepsilon g$. For $i=1,2$ let $U_i(u)=\int_0^u h_i(v)\,dv$, $R_i=U_i^{-1}$
and $\eta_i=h_i\circ R_i$ on $[0,\infty)$. For the definition of $c_m$ on real functions,
extend each $\eta_i$ to negative times by its value at zero.

For every integer $m\ge 2$, put $q=\binom{m}{2}$. The
[first-coalescence mean](first-coal-mean.md) has the following two convergent integral forms,
in calendar time $s$ and in coalescent time $u$ respectively:

$$
c_m(\eta_i)=\int_0^\infty e^{-q R_i(s)}\,ds
          =\int_0^\infty e^{-qu}h_i(u)\,du\qquad(i=1,2).
$$

The means agree for all these sample sizes:

$$
c_m(\eta_1)=c_m(\eta_2).
$$

## Depends on

- [Perturbing a constant population size in coalescent time](coalescent-time-perturbation.md)
- [The function $g$ with vanishing Laplace samples](bounded-function-nonzero-on-a-set-of-positive-me.md)
- [Expected time to the first coalescence](first-coal-mean.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue integral of a real function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Bounds and inverse clocks for the two size histories](bounds-and-inverse-for-perturbed-clocks.md)
- [Survival-integral form of the first-coalescence quantity](first-coal-mean-eq-integral.md)
- [Only nonnegative times enter the first-coalescence mean](first-coal-mean-comp-max.md)
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)
- [Integrability of a decaying exponential on a half-line](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md)
- [Additivity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Sources

- A. Bhaskar and Y. S. Song, [*Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*](https://arxiv.org/pdf/1309.5056v3), Annals of Statistics 42 (2014), §2.1, pp. 5–6 of the arXiv v3 reprint, eqs. (2)–(4), for the finite-mean change of variables $u=R_i(s)$.
- S. Myers, C. Fefferman and N. Patterson, [*Can one learn history from the allelic spectrum?*](https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/TPB_Myers_Allelic_Spectrum_2008_0.pdf), Theoretical Population Biology 73 (2008), §2, eq. (2), and §3, eq. (20) and the following perturbation of a constant, for the vanishing Laplace samples.
- Mathlib, [`Integrable.mono'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L107-L109) for domination by $e^{-2qs/3}$ and $\tfrac32 e^{-qu}$ respectively; `MeasureTheory.integral_add` and `MeasureTheory.integral_smul` for linearity with the zero Laplace samples.
- For substitution with measurable sizes: Mathlib, `MeasureTheory.Measure.ext_of_Ioc`, `MeasureTheory.setIntegral_map` and `setIntegral_withDensity_eq_setIntegral_toReal_smul`, with clock $U_i$ and density $h_i$.
