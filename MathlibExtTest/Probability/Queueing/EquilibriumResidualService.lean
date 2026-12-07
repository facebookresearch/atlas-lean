/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Pareto
import MathlibExt.Probability.Distributions.ExponentialMemoryless
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Queueing.EquilibriumResidualService

/-! # Tests for the equilibrium residual service law -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem dirac_two_mean :
    (∫⁻ x, ENNReal.ofReal x ∂Measure.dirac (2 : ℝ)) = 2 := by
  rw [lintegral_dirac]
  norm_num

-- For constant service 2 the strict tail jumps at 2, including at the atom itself.
example : Measure.dirac (2 : ℝ) (Ioi 0) = 1 ∧ Measure.dirac (2 : ℝ) (Ioi 2) = 0 := by
  norm_num [Measure.dirac_apply' _ measurableSet_Ioi]

-- Independently compute the CDF complement at the atom, then pin the public clause's endpoint.
private theorem dirac_two_survival_at_atom :
    ENNReal.ofReal (1 - cdf (Measure.dirac (2 : ℝ)) 2) = 0 := by
  rw [cdf_eq_real]
  norm_num [Measure.real, Measure.dirac_apply' _ measurableSet_Iic]

example : Measure.dirac (2 : ℝ) (Ioi 2) = 0 := by
  calc
    _ = ENNReal.ofReal (1 - cdf (Measure.dirac (2 : ℝ)) 2) :=
      ((equilibrium_residual_service (Measure.dirac (2 : ℝ))).1 2).symm
    _ = 0 := dirac_two_survival_at_atom

-- The residual law has constant density 1/2 on [0, 2), with no mass elsewhere.
private theorem dirac_two_residual :
    (volume.restrict (Ici 0)).withDensity (fun t ↦ Measure.dirac (2 : ℝ) (Ioi t) /
      (∫⁻ x, ENNReal.ofReal x ∂Measure.dirac (2 : ℝ))) =
    (1 / 2 : ℝ≥0∞) • volume.restrict (Ico 0 (2 : ℝ)) := by
  rw [dirac_two_mean]
  have htail : (fun t : ℝ ↦ Measure.dirac (2 : ℝ) (Ioi t) / 2) =
      (Iio (2 : ℝ)).indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) := by
    funext t
    by_cases ht : t < 2 <;>
      simp [Measure.dirac_apply' _ measurableSet_Ioi, ht, indicator]
  rw [htail, withDensity_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    withDensity_const]
  congr 1
  exact congrArg (volume.restrict) (by ext t; simp [and_comm])

example :
    ((volume.restrict (Ici 0)).withDensity (fun t ↦ Measure.dirac (2 : ℝ) (Ioi t) /
      (∫⁻ x, ENNReal.ofReal x ∂Measure.dirac (2 : ℝ)))) univ = 1 := by
  rw [dirac_two_residual, smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  change 1 / 2 * ENNReal.ofReal 2 = 1
  rw [ENNReal.ofReal_ofNat, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

-- An ordinary polynomial integral gives the moments independently of the service moments.
private theorem dirac_two_residual_moment (n : ℕ) :
    (∫⁻ t, ENNReal.ofReal (t ^ n) ∂(volume.restrict (Ici 0)).withDensity
      (fun t ↦ Measure.dirac (2 : ℝ) (Ioi t) /
        (∫⁻ x, ENNReal.ofReal x ∂Measure.dirac (2 : ℝ)))) =
    ENNReal.ofReal (1 / 2 * ((2 : ℝ) ^ (n + 1) / (n + 1))) := by
  rw [dirac_two_residual, lintegral_smul_measure]
  change (1 / 2 : ℝ≥0∞) * (∫⁻ t in Ico 0 (2 : ℝ), ENNReal.ofReal (t ^ n)) = _
  have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [← hhalf, restrict_Ico_eq_restrict_Ioc]
  have hi := (continuous_pow n).intervalIntegrable (μ := volume) (0 : ℝ) 2
  have hOn : IntegrableOn (fun t : ℝ ↦ t ^ n) (Ioc 0 2) := hi.1
  rw [← ofReal_integral_eq_lintegral_ofReal hOn
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using pow_nonneg ht.1.le n),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

example :
    let ρ := (volume.restrict (Ici 0)).withDensity (fun t ↦ Measure.dirac (2 : ℝ) (Ioi t) /
      (∫⁻ x, ENNReal.ofReal x ∂Measure.dirac (2 : ℝ)))
    (∫⁻ t, ENNReal.ofReal t ∂ρ) = 1 ∧ (∫⁻ t, ENNReal.ofReal (t ^ 2) ∂ρ) = 4 / 3 := by
  dsimp only
  constructor
  · have h := dirac_two_residual_moment 1
    simp only [pow_one] at h
    convert h using 1; norm_num
  · rw [dirac_two_residual_moment 2]
    calc
      _ = ENNReal.ofReal (4 / 3) := by congr 1; norm_num
      _ = 4 / 3 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
        norm_num

-- At rate 2 the mean is 1/2, so the normalized tail is 2 exp(-2t).
private theorem rate_two_residual :
    (volume.restrict (Ici 0)).withDensity (fun t ↦ expMeasure 2 (Ioi t) /
      (∫⁻ x, ENNReal.ofReal x ∂expMeasure 2)) = expMeasure 2 := by
  have hr : (0 : ℝ) < 2 := by norm_num
  let _ := isProbabilityMeasure_expMeasure hr
  have hae : ∀ᵐ x ∂expMeasure 2, 0 ≤ x := ae_nonneg_gammaMeasure 1 2
  have hm : (∫⁻ x, ENNReal.ofReal x ∂expMeasure 2) = ENNReal.ofReal (1 / 2) := by
    have hi : Integrable (fun x : ℝ ↦ x) (expMeasure 2) := integrable_id_expMeasure hr
    rw [← ofReal_integral_eq_lintegral_ofReal hi hae, integral_id_expMeasure hr, one_div]
  rw [hm, ← withDensity_indicator measurableSet_Ici, expMeasure, gammaMeasure]
  apply withDensity_congr_ae
  refine Filter.Eventually.of_forall fun t ↦ ?_
  change (Ici (0 : ℝ)).indicator (fun u ↦ expMeasure 2 (Ioi u) / ENNReal.ofReal (1 / 2)) t =
    exponentialPDF 2 t
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem ht, exponentialPDF_of_nonneg ht]
    have htail : (expMeasure 2).real (Ioi t) = Real.exp (-(2 * t)) := by
      rw [survival_eq_one_sub_cdf, cdf_expMeasure_eq hr, ite_eq_left ht, sub_sub_cancel]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 2) (Ioi t)), ← measureReal_def,
      htail, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    ring
  · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht),
      exponentialPDF_of_neg (lt_of_not_ge ht)]

-- For Pareto(1, 2), the density above 1 is 2x⁻³ and the service mean is 2.
private theorem pareto_pdf_on_Ici (x : ℝ) (hx : 1 ≤ x) :
    paretoPDF 1 2 x = ENNReal.ofReal (2 * x ^ (-3 : ℝ)) := by
  rw [paretoPDF_of_le hx, Real.one_rpow, mul_one]
  norm_num

private theorem pareto_two_mean : (∫⁻ x, ENNReal.ofReal x ∂paretoMeasure 1 2) = 2 := by
  have hpdf : paretoPDF 1 2 = (Ici (1 : ℝ)).indicator
      (fun x ↦ ENNReal.ofReal (2 * x ^ (-3 : ℝ))) := by
    funext x
    by_cases hx : 1 ≤ x
    · rw [indicator_of_mem hx, pareto_pdf_on_Ici x hx]
    · rw [indicator_of_notMem (show x ∉ Ici (1 : ℝ) from hx),
        paretoPDF_of_lt (lt_of_not_ge hx)]
  rw [paretoMeasure, hpdf, withDensity_indicator measurableSet_Ici,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← restrict_Ioi_eq_restrict_Ici]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ ENNReal.ofReal (2 * x ^ (-2 : ℝ)))]
  · have hi := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (c := 1) one_pos).const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hx.le) _)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num [Real.one_rpow]
  · intro x (hx : 1 < x)
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hp : x ^ (-3 : ℝ) * x = x ^ (-2 : ℝ) := by
      calc
        _ = x ^ (-3 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx₀]; norm_num
    change ENNReal.ofReal (2 * x ^ (-3 : ℝ)) * ENNReal.ofReal x = _
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, hp]

private theorem pareto_two_tail (t : ℝ) (ht : 1 < t) :
    paretoMeasure 1 2 (Ioi t) = ENNReal.ofReal (t ^ (-2 : ℝ)) := by
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ ENNReal.ofReal (2 * x ^ (-3 : ℝ)))
      (fun x hx ↦ pareto_pdf_on_Ici x (ht.le.trans hx.le))]
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) ht₀).const_mul 2
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (ht₀.trans hx).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ht₀]
  congr 1
  rw [show (-3 : ℝ) + 1 = -2 by norm_num]
  ring

-- The residual mean diverges: above 1 the integrand is 1/(2t).
private theorem pareto_two_residual_mean :
    (∫⁻ t, ENNReal.ofReal t ∂(volume.restrict (Ici 0)).withDensity
      (fun t ↦ paretoMeasure 1 2 (Ioi t) / (∫⁻ x, ENNReal.ofReal x ∂paretoMeasure 1 2))) = ∞ := by
  rw [pareto_two_mean, lintegral_withDensity_eq_lintegral_mul _
    ((Antitone.measurable (f := fun t : ℝ ↦ paretoMeasure 1 2 (Ioi t))
      fun _ _ h ↦ measure_mono (Ioi_subset_Ioi h)).div_const _) (by fun_prop)]
  have hdiv : (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ))) = ∞ := by
    by_contra h
    have hi := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      exact Real.rpow_nonneg (zero_le_one.trans ht.le) (-1 : ℝ))).mp h
    exact not_integrableOn_Ioi_rpow_of_neg_one_le le_rfl hi
  have hIoi : (∫⁻ t in Ioi (1 : ℝ), (paretoMeasure 1 2 (Ioi t) / 2) * ENNReal.ofReal t) = ∞ := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := fun t ↦ ENNReal.ofReal (t ^ (-1 : ℝ)) / 2)]
    · simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ (by fun_prop), hdiv]
      exact ENNReal.top_mul (by norm_num)
    · intro t (ht : 1 < t)
      have ht₀ : 0 < t := zero_lt_one.trans ht
      have hp : t ^ (-2 : ℝ) * t = t ^ (-1 : ℝ) := by
        calc
          _ = t ^ (-2 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add ht₀]; norm_num
      change (paretoMeasure 1 2 (Ioi t) / 2) * ENNReal.ofReal t = _
      rw [pareto_two_tail t ht]
      simp only [div_eq_mul_inv]
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _), hp]
  apply top_unique
  rw [← hIoi]
  exact lintegral_mono_set (fun t ht ↦ zero_le_one.trans (le_of_lt ht))

private theorem dirac_two_nonneg : Measure.dirac (2 : ℝ) (Iio 0) = 0 := by
  norm_num [Measure.dirac_apply' _ measurableSet_Iio]

example : equilibriumResidualMeasure (Measure.dirac (2 : ℝ)) univ = 1 := by
  apply equilibriumResidualMeasure_univ dirac_two_nonneg <;> rw [dirac_two_mean] <;> norm_num

-- A client recovers the independently computed mean 1 from the service law's second moment 4.
example : (∫⁻ t, ENNReal.ofReal t ∂equilibriumResidualMeasure (Measure.dirac (2 : ℝ))) = 1 := by
  have hp : (0 : ℝ≥0∞) < ∫⁻ x, ENNReal.ofReal x ∂Measure.dirac (2 : ℝ) := by
    rw [dirac_two_mean]
    norm_num
  have hf : (∫⁻ x, ENNReal.ofReal x ∂Measure.dirac (2 : ℝ)) < ∞ := by
    rw [dirac_two_mean]
    norm_num
  have h₂ : (∫⁻ x, ENNReal.ofReal (x ^ (1 + 1 : ℕ)) ∂Measure.dirac (2 : ℝ)) = 4 := by
    rw [lintegral_dirac]
    norm_num
  have h := lintegral_pow_equilibriumResidualMeasure dirac_two_nonneg hp hf 1
  rw [h₂, dirac_two_mean] at h
  simp only [pow_one] at h
  convert h using 1; norm_num [ENNReal.div_self]

-- Check the exponential client on the named measure, as well as the direct density computation.
example : equilibriumResidualMeasure (expMeasure 2) = expMeasure 2 := by
  exact equilibriumResidualMeasure_expMeasure (by norm_num)

example : equilibriumResidualMeasure (expMeasure 2) = expMeasure 2 := by
  rw [equilibriumResidualMeasure_eq_withDensity, rate_two_residual]

-- At the independently computed Pareto mean, the moment formula must give the same divergence.
example : (∫⁻ x, ENNReal.ofReal (x ^ (2 : ℕ)) ∂paretoMeasure 1 2) / 4 = ∞ := by
  have hs : paretoMeasure 1 2 (Iio 0) = 0 := by
    rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
    trans ∫⁻ _ in Iio (0 : ℝ), (0 : ℝ≥0∞)
    · exact setLIntegral_congr_fun measurableSet_Iio fun x hx ↦
        paretoPDF_of_lt (lt_trans hx zero_lt_one)
    · simp
  have hp : (0 : ℝ≥0∞) < ∫⁻ x, ENNReal.ofReal x ∂paretoMeasure 1 2 := by
    rw [pareto_two_mean]
    norm_num
  have hf : (∫⁻ x, ENNReal.ofReal x ∂paretoMeasure 1 2) < ∞ := by
    rw [pareto_two_mean]
    norm_num
  have h := lintegral_pow_equilibriumResidualMeasure hs hp hf 1
  calc
    _ = ∫⁻ t, ENNReal.ofReal t ∂equilibriumResidualMeasure (paretoMeasure 1 2) := by
      convert h.symm using 1 <;> norm_num [pow_one, pareto_two_mean]
    _ = ∞ := by rw [equilibriumResidualMeasure_eq_withDensity, pareto_two_residual_mean]
