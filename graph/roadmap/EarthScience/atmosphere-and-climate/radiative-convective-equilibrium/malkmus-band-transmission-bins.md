# Transmission-preserving bins for a Malkmus band

Fix a homogeneous path without scattering and an absorber amount $u>0$. For a single Malkmus band, let $S>0$ and $B>0$ parametrise line strength and line half-width, respectively. For absorption coefficient $k>0$ the model density is

$$
f(k)=\frac{\sqrt{BS}}{2k^{3/2}}
\exp\!\left[\frac{\pi B}{4}\left(2-\frac{S}{k}-\frac{k}{S}\right)\right].
$$

Choose any integer $n\geq 1$ and cut points $0=b_0<b_1<\cdots<b_n=+\infty$, with finite interior cuts. For each $i=1,\ldots,n$ let $I_i=(b_{i-1},b_i]$ within the positive real axis, so the last bin includes the whole remaining tail. Write

$$
\Delta g_i=\int_{I_i}f(k)\,dk,\qquad
\Delta h_i=\int_{I_i}f(k)e^{-ku}\,dk,\qquad
\bar k_i(u)=\frac{1}{u}\log\frac{\Delta g_i}{\Delta h_i}.
$$

Here the integrals are with respect to Lebesgue measure and $\log$ is natural. With these coefficients evaluated at the **same** $u$ as the transmission, the finite sum preserves the band transmission exactly:

$$
\sum_{i=1}^n \Delta g_i\, e^{-\bar k_i(u)u}
=\int_0^\infty f(k)e^{-ku}\,dk.
$$

## Depends on

None.

## Proof depends on

- [Integrability of the Bessel integrand](../../../Analysis/special-functions/bessel-kernel/integrable-on-exp-neg-mul-add-inv-mul-cp.md) and [integrability of a constant left multiple](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md) for a majorant on the whole positive axis. Use `Complex.norm_cpow_eq_rpow_re_of_pos` and `MeasureTheory.Integrable.norm` for its real-valued form.
- `Real.exp_pos`, `Real.exp_le_one_iff`, `MeasureTheory.Integrable.mono_nonneg` and `MeasureTheory.IntegrableOn.mono_set` for domination by an integrable function and restriction to bins.
- [Lebesgue measure of a half-open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md), `MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae` and [monotonicity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md) for the bin bounds $0<\Delta h_i\leq\Delta g_i<\infty$, including the bin next to zero and the unbounded bin.
- `Real.exp_log` and `Real.exp_neg` for the logarithmic coefficients.
- `measurableSet_Ioc`, `measurableSet_Ioi` and `MeasureTheory.integral_iUnion_fintype` for integration over a finite family of pairwise disjoint measurable bins with an integrable restriction to each bin.

## Sources

- A. A. Lacis and V. Oinas, [*A Description of the Correlated k Distribution Method for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in Vertically Inhomogeneous Atmospheres*](https://www.giss.nasa.gov/pubs/docs/1991/1991_Lacis_la01100t.pdf), J. Geophys. Res. 96 (1991), §§2.1–2.2, p. 9033, (7) and (9); §3.1, p. 9036, (17)–(18); §3.4, pp. 9037–9038, (23), (25)–(27) and the text following (27). The right side uses their integral (7) for the transmission in (27). The cuts are in coefficient space rather than cumulative probability; endpoint assignment is a convention here. The logarithmic formula (26) is for positive $u$, not the limiting prescription (28).
- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the proof prerequisites above: `MeasureTheory/Function/L1Space/Integrable.lean`, lines 95–99 and 576; `MeasureTheory/Integral/IntegrableOn.lean`, line 130; `MeasureTheory/Constructions/BorelSpace/Order.lean`, lines 197 and 211; [set integrals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L132-L136), lines 132–136 and 629–632; `Analysis/SpecialFunctions/Pow/Real.lean`, line 337; `Analysis/SpecialFunctions/Log/Basic.lean`, line 58; `Analysis/Complex/Exponential.lean`, lines 236, 279 and 335. Paths are relative to `Mathlib/`.
