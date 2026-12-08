/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The arcsine distribution

The standard arcsine distribution `arcsineMeasure` is the probability measure on `ℝ` with density
`1 / (π √(x (1 - x)))` on `(0, 1)` and `0` elsewhere (`arcsinePDFReal`). It is the limit law of
`L_{2n} / (2n)`, where `L_{2n}` is the time of the last visit to `0` up to time `2n` of a simple
random walk, and the law of the last zero of Brownian motion before time `1` (R. Durrett,
*Probability: Theory and Examples*, Version 5, Theorem 4.9.5 and Example 7.4.3). Its
distribution function is `(2 / π) arcsin √x` on `(0, 1)`, which gives the law its name, and it is
the beta law `Beta(1/2, 1/2)` of Mathlib's `betaMeasure`.

## Main definitions

* `ProbabilityTheory.arcsinePDFReal`: the arcsine density.
* `ProbabilityTheory.arcsineMeasure`: the measure with that density with respect to Lebesgue
  measure.

## Main results

* `ProbabilityTheory.beta_one_half_one_half`: `B(1/2, 1/2) = π`.
* `ProbabilityTheory.arcsineMeasure_eq_betaMeasure`: `arcsineMeasure = betaMeasure (1/2) (1/2)`.
* `ProbabilityTheory.integral_arcsinePDFReal`: the density integrates to `1`, and
  `arcsineMeasure` is a probability measure (an instance).
* `ProbabilityTheory.arcsineMeasure_absolutelyContinuous`: `arcsineMeasure` is absolutely
  continuous with respect to Lebesgue measure, with Radon–Nikodym derivative the density.
* `ProbabilityTheory.ae_mem_Ioo_arcsineMeasure`: almost every point lies in `(0, 1)`.
* `ProbabilityTheory.cdf_arcsineMeasure`: the distribution function is `0` on `(-∞, 0]`,
  `(2 / π) arcsin √x` on `(0, 1)` and `1` on `[1, ∞)`.
* `ProbabilityTheory.arcsinePDFReal_shape`: the density is symmetric about `1/2`, strictly
  decreasing on `(0, 1/2]`, strictly increasing on `[1/2, 1)`, with minimum `2 / π` at `1/2`,
  and it tends to `+∞` at `0` and at `1`.

## Implementation notes

The density is defined on all of `ℝ`, with the value `0` outside `(0, 1)`; Durrett gives it on
`(0, 1)`. The distribution function is computed by the fundamental theorem of calculus from the
derivative `1 / (2 √x √(1 - x))` of `arcsin √x` on `(0, 1)`; the integrability of the density near
`0` comes from that of a nonnegative derivative.

## References

* R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019), Theorem 4.9.5 and
  the remark after it (p. 265), the remark after Theorem 4.9.6 (p. 266), and Example 7.4.3,
  Eq. (7.4.7) and the remark after it (p. 374).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace ProbabilityTheory

/-- **Density of the arcsine distribution.** For a real number `x`, the number
`1 / (π √(x (1 - x)))` if `0 < x < 1`, and `0` otherwise.

Source: introduced here, for the density `π⁻¹ (x (1 - x))^{-1/2}` of the arcsine law of
R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019), Theorem 4.9.5
(p. 265), which is stated there for `0 < x < 1`. -/
noncomputable def arcsinePDFReal (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then 1 / (π * √(x * (1 - x))) else 0

/-- **Arcsine distribution.** The measure on `ℝ` with density `arcsinePDFReal` with respect to
Lebesgue measure: the measure of a measurable set `s` is the Lebesgue integral of
`arcsinePDFReal` over `s`.

Source: R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019),
Theorem 4.9.5 and the remark after it (p. 265), the arcsine law with density
`π⁻¹ (x (1 - x))^{-1/2}` on `(0, 1)`. -/
noncomputable def arcsineMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (arcsinePDFReal x)

private theorem arcsinePDFReal_of_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    arcsinePDFReal x = 1 / (π * √(x * (1 - x))) := by
  simp only [arcsinePDFReal, hx.1, hx.2, and_self, ↓reduceIte]

private theorem arcsinePDFReal_of_notMem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    arcsinePDFReal x = 0 := by
  have h : ¬(0 < x ∧ x < 1) := hx
  simp only [arcsinePDFReal, h, ↓reduceIte]

private theorem arcsinePDFReal_nonneg (x : ℝ) : 0 ≤ arcsinePDFReal x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [arcsinePDFReal_of_mem hx]
    positivity
  · rw [arcsinePDFReal_of_notMem hx]

private theorem measurable_arcsinePDFReal : Measurable arcsinePDFReal :=
  Measurable.ite measurableSet_Ioo (by fun_prop) (by fun_prop)

/-- **The beta function at `(1/2, 1/2)`.** `B(1/2, 1/2) = Γ(1/2) Γ(1/2) / Γ(1) = π`.

Source: derived here, from `Γ(1/2) = √π` (Mathlib's `Real.Gamma_one_half_eq`). -/
theorem beta_one_half_one_half : beta (1 / 2) (1 / 2) = π := by
  rw [beta, Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
    div_one, Real.mul_self_sqrt pi_pos.le]

private theorem arcsinePDFReal_eq_betaPDFReal (x : ℝ) :
    arcsinePDFReal x = betaPDFReal (1 / 2) (1 / 2) x := by
  by_cases hx : 0 < x ∧ x < 1
  · have h1 : 0 < 1 - x := by linarith [hx.2]
    simp only [arcsinePDFReal, betaPDFReal, hx, and_self, ↓reduceIte]
    rw [beta_one_half_one_half, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hx.1.le, Real.rpow_neg h1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hx.1.le]
    have h2 := Real.sqrt_pos.2 hx.1
    have h3 := Real.sqrt_pos.2 h1
    field_simp
  · simp only [arcsinePDFReal, betaPDFReal, hx, ↓reduceIte]

/-- **The arcsine distribution is `Beta(1/2, 1/2)`.** `arcsineMeasure` is Mathlib's
`betaMeasure (1 / 2) (1 / 2)`, the measure with density `x^{-1/2} (1 - x)^{-1/2} / B(1/2, 1/2)` on
`(0, 1)` and `0` elsewhere.

Source: derived here, from `B(1/2, 1/2) = π` (`beta_one_half_one_half`). -/
theorem arcsineMeasure_eq_betaMeasure : arcsineMeasure = betaMeasure (1 / 2) (1 / 2) := by
  rw [arcsineMeasure, betaMeasure]
  congr 1
  funext x
  rw [betaPDF, arcsinePDFReal_eq_betaPDFReal]

/-- **The arcsine density integrates to one.** `∫ arcsinePDFReal x dx = 1`, the integral over
`ℝ` with respect to Lebesgue measure.

Source: R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019), Example
7.4.3, Eq. (7.4.7) (p. 374), at `s = 1`. -/
theorem integral_arcsinePDFReal : ∫ x, arcsinePDFReal x = 1 := by
  simp_rw [arcsinePDFReal_eq_betaPDFReal]
  exact integral_betaPDFReal (by norm_num) (by norm_num)

/-- **The arcsine distribution is a probability measure.**

Source: R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019), Example
7.4.3, Eq. (7.4.7) (p. 374), at `s = 1`. -/
instance isProbabilityMeasure_arcsineMeasure : IsProbabilityMeasure arcsineMeasure := by
  rw [arcsineMeasure_eq_betaMeasure]
  exact isProbabilityMeasureBeta (by norm_num) (by norm_num)

/-- **The arcsine distribution is absolutely continuous, with the arcsine density.**
`arcsineMeasure` is absolutely continuous with respect to Lebesgue measure, and its
Radon–Nikodym derivative with respect to Lebesgue measure equals `arcsinePDFReal x`, as an
extended nonnegative real number, for Lebesgue-almost every `x`.

Source: R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019),
Theorem 4.9.5 (p. 265), the density `π⁻¹ (x (1 - x))^{-1/2}` of the arcsine law. -/
theorem arcsineMeasure_absolutelyContinuous :
    arcsineMeasure ≪ volume ∧
      arcsineMeasure.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (arcsinePDFReal x) :=
  ⟨withDensity_absolutelyContinuous _ _,
    Measure.rnDeriv_withDensity _ measurable_arcsinePDFReal.ennreal_ofReal⟩

/-- **The arcsine distribution lives on `(0, 1)`.** For `arcsineMeasure`, almost every real
number lies in the open interval `(0, 1)`.

Source: derived here, from the vanishing of the density outside `(0, 1)`. -/
theorem ae_mem_Ioo_arcsineMeasure : ∀ᵐ x ∂arcsineMeasure, x ∈ Ioo (0 : ℝ) 1 := by
  rw [arcsineMeasure_eq_betaMeasure]
  exact ae_mem_Ioo_betaMeasure _ _

-- The derivative of `(2 / π) arcsin √t` is the arcsine density on `(0, 1)`.
private theorem hasDerivAt_arcsin_sqrt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => 2 / π * arcsin √t) (arcsinePDFReal x) x := by
  have hs := Real.sqrt_pos.2 hx.1
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hs1 : √x < 1 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have h := ((Real.hasDerivAt_arcsin (by linarith) hs1.ne).comp x
    (Real.hasDerivAt_sqrt hx.1.ne')).const_mul (2 / π)
  refine h.congr_deriv ?_
  rw [arcsinePDFReal_of_mem hx, Real.sq_sqrt hx.1.le, Real.sqrt_mul hx.1.le]
  have h2 := Real.sqrt_pos.2 h1
  field_simp

-- The arcsine measure of `(-∞, x]` for `0 ≤ x ≤ 1`.
private theorem arcsineMeasure_Iic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    arcsineMeasure (Iic x) = ENNReal.ofReal (2 / π * arcsin √x) := by
  set G : ℝ → ℝ := fun t => 2 / π * arcsin √t with hGdef
  have hG : Continuous G :=
    continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt G (arcsinePDFReal t) t := fun t ht =>
    hasDerivAt_arcsin_sqrt ⟨ht.1, ht.2.trans_le hx1⟩
  have hint : IntegrableOn arcsinePDFReal (Ioc 0 x) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hG.continuousOn hderiv
      fun t _ => arcsinePDFReal_nonneg t
  rw [arcsineMeasure, withDensity_apply _ measurableSet_Iic, ← Iic_union_Ioc_eq_Iic hx0,
    lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
    setLIntegral_eq_zero measurableSet_Iic fun t (ht : t ≤ 0) => by
      simp [arcsinePDFReal_of_notMem (show t ∉ Ioo 0 1 from fun h => (not_lt.2 ht) h.1)],
    zero_add, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t => arcsinePDFReal_nonneg t),
    ← intervalIntegral.integral_of_le hx0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hG.continuousOn hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx0).2 hint)]
  simp [hGdef]

-- The distribution function is `(2 / π) arcsin √x` for every real `x`, with `√x = 0` for
-- `x ≤ 0` and `arcsin y = π / 2` for `y ≥ 1`.
private theorem cdf_arcsineMeasure_eq (x : ℝ) : cdf arcsineMeasure x = 2 / π * arcsin √x := by
  rw [cdf_eq_real, measureReal_def]
  rcases le_or_gt x 0 with h0 | h0
  · have hle : arcsineMeasure (Iic x) ≤ arcsineMeasure (Iic 0) :=
      measure_mono (Iic_subset_Iic.2 h0)
    rw [arcsineMeasure_Iic le_rfl zero_le_one, Real.sqrt_zero, Real.arcsin_zero, mul_zero,
      ENNReal.ofReal_zero] at hle
    rw [nonpos_iff_eq_zero.1 hle, Real.sqrt_eq_zero'.2 h0, Real.arcsin_zero, mul_zero,
      ENNReal.toReal_zero]
  · rcases le_or_gt x 1 with h1 | h1
    · rw [arcsineMeasure_Iic h0.le h1, ENNReal.toReal_ofReal]
      exact mul_nonneg (by positivity) (Real.arcsin_nonneg.2 (Real.sqrt_nonneg x))
    · have hge : arcsineMeasure (Iic 1) ≤ arcsineMeasure (Iic x) :=
        measure_mono (Iic_subset_Iic.2 h1.le)
      rw [arcsineMeasure_Iic zero_le_one le_rfl, Real.sqrt_one, Real.arcsin_one,
        show 2 / π * (π / 2) = 1 by field_simp, ENNReal.ofReal_one] at hge
      rw [le_antisymm prob_le_one hge, ENNReal.toReal_one,
        Real.arcsin_of_one_le (Real.one_le_sqrt.2 h1.le)]
      field_simp

/-- **Distribution function of the arcsine distribution.** For every real `x`, the distribution
function of `arcsineMeasure` at `x`, the measure of `(-∞, x]`, is `0` if `x ≤ 0`,
`(2 / π) arcsin √x` if `0 < x < 1`, and `1` if `x ≥ 1`.

Source: R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019), the remark
after Theorem 4.9.5 (p. 265), `∫_a^b π⁻¹ (x (1 - x))^{-1/2} dx = (2 / π) (arcsin √b - arcsin √a)`
for `0 < a < b < 1`, and Example 7.4.3, Eq. (7.4.7) (p. 374), the integral `(2 / π) arcsin √s`
of the density over `[0, s]`. Derived here: the values for `x ≤ 0` and `x ≥ 1`. -/
theorem cdf_arcsineMeasure (x : ℝ) :
    cdf arcsineMeasure x = if x ≤ 0 then 0 else if x < 1 then 2 / π * arcsin √x else 1 := by
  rw [cdf_arcsineMeasure_eq]
  split_ifs with h0 h1
  · rw [Real.sqrt_eq_zero'.2 h0, Real.arcsin_zero, mul_zero]
  · rfl
  · rw [Real.arcsin_of_one_le (Real.one_le_sqrt.2 (not_lt.1 h1))]
    field_simp

/-- **Shape of the arcsine density.** The density is symmetric about `1/2`:
`arcsinePDFReal (1 - x) = arcsinePDFReal x` for every real `x`. It is strictly decreasing on
`(0, 1/2]` and strictly increasing on `[1/2, 1)`; its value at `1/2` is `2 / π`, the least value
it takes on `(0, 1)`; and it tends to `+∞` as `x → 0` from above and as `x → 1` from below.

Source: R. Durrett, *Probability: Theory and Examples*, Version 5 (January 11, 2019), the remark
after Theorem 4.9.6 (p. 266), where the density has a minimum at `x = 1/2` and tends to `∞` as
`x → 0` or `1`, and the remark after Eq. (7.4.7) (p. 374), where it is symmetric about `1/2`.
Derived here: the strict monotonicity on each half and the value `2 / π`. -/
theorem arcsinePDFReal_shape :
    (∀ x, arcsinePDFReal (1 - x) = arcsinePDFReal x) ∧
      StrictAntiOn arcsinePDFReal (Ioc 0 (1 / 2)) ∧
      StrictMonoOn arcsinePDFReal (Ico (1 / 2) 1) ∧
      arcsinePDFReal (1 / 2) = 2 / π ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, arcsinePDFReal (1 / 2) ≤ arcsinePDFReal x) ∧
      Tendsto arcsinePDFReal (𝓝[>] 0) atTop ∧ Tendsto arcsinePDFReal (𝓝[<] 1) atTop := by
  have hsymm : ∀ x, arcsinePDFReal (1 - x) = arcsinePDFReal x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [arcsinePDFReal_of_mem hx, arcsinePDFReal_of_mem hx',
        show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring]
    · have hx' : 1 - x ∉ Ioo (0 : ℝ) 1 := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [arcsinePDFReal_of_notMem hx, arcsinePDFReal_of_notMem hx']
  have hanti : StrictAntiOn arcsinePDFReal (Ioc 0 (1 / 2)) := by
    intro a ha b hb hab
    have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
    have hb' : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, by linarith [hb.2]⟩
    rw [arcsinePDFReal_of_mem ha', arcsinePDFReal_of_mem hb']
    have hpa : 0 < a * (1 - a) := mul_pos ha.1 (by linarith [ha.2])
    have hlt : a * (1 - a) < b * (1 - b) := by nlinarith [hb.2]
    exact one_div_lt_one_div_of_lt (mul_pos pi_pos (Real.sqrt_pos.2 hpa))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hpa.le hlt) pi_pos)
  have hmono : StrictMonoOn arcsinePDFReal (Ico (1 / 2) 1) := by
    intro a ha b hb hab
    rw [← hsymm a, ← hsymm b]
    exact hanti ⟨by linarith [hb.2], by linarith [ha.1]⟩ ⟨by linarith [ha.2, hb.2], by
      linarith [ha.1]⟩ (by linarith)
  have hhalf : arcsinePDFReal (1 / 2) = 2 / π := by
    rw [arcsinePDFReal_of_mem ⟨by norm_num, by norm_num⟩,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp
  have hmin : ∀ x ∈ Ioo (0 : ℝ) 1, arcsinePDFReal (1 / 2) ≤ arcsinePDFReal x := by
    intro x hx
    rcases le_or_gt x (1 / 2) with h | h
    · exact hanti.antitoneOn ⟨hx.1, h⟩ ⟨by norm_num, le_rfl⟩ h
    · exact hmono.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨h.le, hx.2⟩ h.le
  have hlim0 : Tendsto arcsinePDFReal (𝓝[>] 0) atTop := by
    have hcont : Tendsto (fun x : ℝ => π * √(x * (1 - x))) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : Continuous fun x : ℝ => π * √(x * (1 - x)) := by fun_prop
        have h := hc.tendsto 0
        simp only [zero_mul, Real.sqrt_zero, mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
        exact mul_pos pi_pos (Real.sqrt_pos.2 (mul_pos hx.1 (by linarith [hx.2])))
    refine hcont.inv_tendsto_nhdsGT_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    rw [arcsinePDFReal_of_mem hx, Pi.inv_apply, one_div]
  have hlim1 : Tendsto arcsinePDFReal (𝓝[<] 1) atTop := by
    have hmap : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 hx
    exact (hlim0.comp hmap).congr fun x => hsymm x
  exact ⟨hsymm, hanti, hmono, hhalf, hmin, hlim0, hlim1⟩

end ProbabilityTheory
