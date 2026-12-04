/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gamma laws of natural shape and their convolution

For a natural number `n` and a rate `r`, the gamma law of shape `n + 1` (the Erlang law) has the
density `r ^ (n + 1) / n ! * x ^ n * exp (-(r * x))` at `x ≥ 0`
(`ProbabilityTheory.gammaPDF_natCast_add_one_of_nonneg`). For `r > 0`, convolving it with the
exponential law of rate `r` gives the gamma law of shape `n + 2` and rate `r`, both for the
densities (`ProbabilityTheory.lintegral_gammaPDF_natCast_add_one_mul_gammaPDF_one`) and for the
laws (`ProbabilityTheory.gammaMeasure_natCast_add_one_conv_expMeasure`). By induction, a sum of
`n + 1` independent exponential variables of rate `r` has the gamma law of shape `n + 1` and rate
`r` (`ProbabilityTheory.PoissonProcess.hasLaw_arrivalTime`).
-/

open MeasureTheory Set

open scoped ENNReal

namespace ProbabilityTheory

@[expose] public section

noncomputable section

lemma gammaPDF_natCast_add_one_of_nonneg (n : ℕ) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gammaPDF (n + 1) r x =
      ENNReal.ofReal (r ^ (n + 1) / (n.factorial : ℝ) * x ^ n * Real.exp (-(r * x))) := by
  rw [gammaPDF_of_nonneg hx, Real.Gamma_nat_eq_factorial]
  simp only [add_sub_cancel_right]
  rw [← Nat.cast_add_one, Real.rpow_natCast, Real.rpow_natCast]

private lemma erlang_conv_integrand (n : ℕ) (r x y : ℝ) (hr : 0 < r) :
    gammaPDF (n + 1) r y * gammaPDF 1 r (-y + x) =
      (Icc 0 x).indicator
        (fun y ↦ ENNReal.ofReal
          (r ^ (n + 1) / (n.factorial : ℝ) * r * Real.exp (-(r * x)) * y ^ n)) y := by
  by_cases hy : 0 ≤ y
  · by_cases hxy : y ≤ x
    · rw [gammaPDF_natCast_add_one_of_nonneg n r hy]
      change ENNReal.ofReal _ * exponentialPDF r (-y + x) = _
      rw [exponentialPDF_of_nonneg (by linarith),
        indicator_of_mem (show y ∈ Icc 0 x from ⟨hy, hxy⟩)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have he : Real.exp (-(r * y)) * Real.exp (-(r * (-y + x))) =
          Real.exp (-(r * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = r ^ (n + 1) / (n.factorial : ℝ) * r *
            (Real.exp (-(r * y)) * Real.exp (-(r * (-y + x)))) * y ^ n := by ring
        _ = _ := by rw [he]
    · rw [gammaPDF_of_neg (show -y + x < 0 by linarith), mul_zero,
        indicator_of_notMem (by simp [hxy])]
  · rw [gammaPDF_of_neg (lt_of_not_ge hy), zero_mul,
      indicator_of_notMem (by simp [hy])]

lemma lintegral_gammaPDF_natCast_add_one_mul_gammaPDF_one (n : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫⁻ y, gammaPDF (n + 1) r y * gammaPDF 1 r (-y + x)) =
      gammaPDF (n + 2) r x := by
  simp_rw [erlang_conv_integrand n r x _ hr]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases hx : 0 ≤ x
  · rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous (fun y : ℝ ↦
        r ^ (n + 1) / (n.factorial : ℝ) * r * Real.exp (-(r * x)) * y ^ n)).integrableOn_Icc)]
    · rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx, integral_pow]
      rw [show (n : ℝ) + 2 = (n + 1 : ℕ) + 1 by push_cast; ring]
      rw [gammaPDF_natCast_add_one_of_nonneg (n + 1) r hx]
      congr 1
      simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact mul_nonneg (by positivity) (pow_nonneg hy.1 n)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hx), Measure.restrict_empty, lintegral_zero_measure,
      gammaPDF_of_neg (lt_of_not_ge hx)]

lemma gammaMeasure_natCast_add_one_conv_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    gammaMeasure (n + 1) r ∗ expMeasure r = gammaMeasure (n + 2) r := by
  unfold expMeasure gammaMeasure
  rw [conv_withDensity_eq_lconvolution (by unfold gammaPDF; fun_prop)
    (by unfold gammaPDF; fun_prop)]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun x ↦
    lintegral_gammaPDF_natCast_add_one_mul_gammaPDF_one n hr x

end

end

end ProbabilityTheory
