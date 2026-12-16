/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BenArousGuionnet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The zero of the Ben Arous–Guionnet rate function on concrete laws -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open MathlibExt.Probability.BenArousGuionnetWanted

/-- The semicircle law, as a probability measure. -/
private noncomputable def semicircle : ProbabilityMeasure ℝ := ⟨semicircleReal, inferInstance⟩

/-- The uniform law on `[0, 1]`. -/
private noncomputable def uniform01 : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc 0 1), ⟨by simp⟩⟩

-- The semicircle law is a zero of the rate function, for every `β > 0`.
example {β : ℝ} (hβ : 0 < β) : benArousGuionnetRate β semicircle = 0 :=
  (benArousGuionnetRate_eq_zero_iff hβ semicircle).2 rfl

-- Conversely, a zero is the semicircle law, so its second moment is the Catalan number `C₁ = 1`.
example (μ : ProbabilityMeasure ℝ) (h : benArousGuionnetRate 2 μ = 0) :
    ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 := by
  rw [(benArousGuionnetRate_eq_zero_iff two_pos μ).1 h]
  have h1 := integral_pow_two_mul_semicircleReal 1
  rwa [mul_one, catalan_one, Nat.cast_one] at h1

-- A point mass is no zero: the kernel is infinite on the diagonal, so its rate is infinite.
example {β : ℝ} (hβ : 0 < β) :
    benArousGuionnetRate β ⟨Measure.dirac 0, inferInstance⟩ = ∞ := by
  have hβ2 : ENNReal.ofReal (β / 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  simp [benArousGuionnetRate, logEnergyKernel, ENNReal.mul_top hβ2]

-- The hypothesis `0 < β` cannot be dropped: at `β = 0` every law is a zero.
example (μ : ProbabilityMeasure ℝ) : benArousGuionnetRate 0 μ = 0 := by
  simp [benArousGuionnetRate]

-- Off the semicircle law the rate function is a genuine energy, not `∞`: the uniform law on
-- `[0, 1]` has a finite rate, which is not zero since its second moment is `1/3`, not `1`.
example {β : ℝ} (hβ : 0 < β) :
    benArousGuionnetRate β uniform01 ≠ 0 ∧ benArousGuionnetRate β uniform01 ≠ ∞ := by
  refine ⟨fun h => ?_, ?_⟩
  · have hσ := (benArousGuionnetRate_eq_zero_iff hβ uniform01).1 h
    have h1 := integral_pow_two_mul_semicircleReal 1
    rw [mul_one, catalan_one, Nat.cast_one, ← hσ] at h1
    change ∫ x in Icc (0 : ℝ) 1, x ^ 2 = 1 at h1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow] at h1
    norm_num at h1
  · -- `logEnergyKernel x y ≤ ‖log (x - y)‖ + 1` for `x ≠ y` in `[0, 1]`, and `log` is
    -- integrable on `[-1, 1]`.
    set L := ∫⁻ u in Icc (-1 : ℝ) 1, ‖Real.log u‖ₑ
    have hL : L < ∞ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
        (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1))).hasFiniteIntegral
    have hk : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≠ y →
        logEnergyKernel x y ≤ (Icc (-1 : ℝ) 1).indicator (fun u => ‖Real.log u‖ₑ) (x - y) + 1 := by
      intro x hx y hy hxy
      have hmem : x - y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      simp only [logEnergyKernel, hxy, ↓reduceIte]
      rw [indicator_of_mem hmem, Real.log_inv, Real.log_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (abs_nonneg _) zero_le_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos two_pos (by norm_num); norm_num at this; exact this
      nlinarith [neg_le_abs (Real.log (x - y)), hx.1, hx.2, hy.1, hy.2]
    have hinner : ∀ x ∈ Icc (0 : ℝ) 1,
        ∫⁻ y in Icc (0 : ℝ) 1, logEnergyKernel x y ≤ L + 1 := by
      intro x hx
      have hmeas : Measurable fun y : ℝ =>
          (Icc (-1 : ℝ) 1).indicator (fun u => ‖Real.log u‖ₑ) (x - y) :=
        ((Real.measurable_log.eNorm).indicator measurableSet_Icc).comp
          (measurable_const.sub measurable_id)
      calc ∫⁻ y in Icc (0 : ℝ) 1, logEnergyKernel x y
          ≤ ∫⁻ y in Icc (0 : ℝ) 1,
              ((Icc (-1 : ℝ) 1).indicator (fun u => ‖Real.log u‖ₑ) (x - y) + 1) := by
            refine setLIntegral_mono_ae (hmeas.add measurable_const).aemeasurable ?_
            filter_upwards [(countable_singleton x).ae_notMem volume] with y hyx hy
            exact hk x hx y hy (Ne.symm hyx)
        _ ≤ (∫⁻ y, (Icc (-1 : ℝ) 1).indicator (fun u => ‖Real.log u‖ₑ) (x - y)) + 1 := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc,
              sub_zero, ENNReal.ofReal_one, one_mul]
            gcongr
            exact Measure.restrict_le_self
        _ = L + 1 := by
            rw [lintegral_sub_left_eq_self (fun u => (Icc (-1 : ℝ) 1).indicator
              (fun u => ‖Real.log u‖ₑ) u) x, lintegral_indicator measurableSet_Icc]
    have hJ : ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂(uniform01 : Measure ℝ) ∂(uniform01 : Measure ℝ)
        ≠ ∞ := by
      change ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ y in Icc (0 : ℝ) 1, logEnergyKernel x y ≠ ∞
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in Icc (0 : ℝ) 1, (L + 1))
        ?_ (setLIntegral_mono' measurableSet_Icc hinner)
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      exact ENNReal.add_ne_top.mpr ⟨hL.ne, ENNReal.one_ne_top⟩
    exact ENNReal.sub_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ)
