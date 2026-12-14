/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.OrliczSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Filter
open scoped ENNReal Topology

private def absYoung (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal |x|

private lemma absYoung_spec : IsOrliczYoungFunction absYoung where
  measurable := ENNReal.measurable_ofReal.comp continuous_abs.measurable
  even := by intro x; simp [absYoung]
  zero := by simp [absYoung]
  convex := by
    intro x y a b ha hb _
    simp only [absYoung, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
      ← ENNReal.ofReal_add (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  finiteNearZero := ⟨1, zero_lt_one, fun _ _ => ENNReal.ofReal_lt_top⟩
  tendstoTop := by
    refine ENNReal.tendsto_ofReal_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [absYoung, abs_of_nonneg hx]

-- A nonzero class can have modular greater than one yet belong at a smaller positive scale.
example : Orlicz.modular (Measure.dirac (0 : ℝ)) absYoung 1 (AEEqFun.const ℝ (-3)) = 3 := by
  calc
    _ = ∫⁻ _ : ℝ, (3 : ℝ≥0∞) ∂Measure.dirac (0 : ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [AEEqFun.coeFn_const (μ := Measure.dirac (0 : ℝ)) ℝ (-3 : ℝ)] with ω hω
      norm_num [hω, absYoung]
    _ = 3 := by simp

example : (AEEqFun.const ℝ (-3) : ℝ →ₘ[Measure.dirac (0 : ℝ)] ℝ) ∈
    Orlicz.space _ absYoung absYoung_spec := by
  apply Orlicz.hasFiniteModular_of_bounded absYoung_spec (B := 3) (by norm_num)
  filter_upwards [AEEqFun.coeFn_const (μ := Measure.dirac (0 : ℝ)) ℝ (-3 : ℝ)] with ω hω
  norm_num [hω]

example : Orlicz.luxemburgGauge (Measure.dirac (0 : ℝ)) absYoung (AEEqFun.const ℝ 2) = 2 := by
  have hm (c : ℝ) : Orlicz.modular (Measure.dirac (0 : ℝ)) absYoung c⁻¹
      (AEEqFun.const ℝ 2) = ENNReal.ofReal |c⁻¹ * 2| := by
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal |c⁻¹ * 2| ∂Measure.dirac (0 : ℝ) := by
        apply lintegral_congr_ae
        filter_upwards [AEEqFun.coeFn_const (μ := Measure.dirac (0 : ℝ)) ℝ (2 : ℝ)] with ω hω
        simp [absYoung, hω]
      _ = _ := by simp
  unfold Orlicz.luxemburgGauge
  apply le_antisymm
  · refine iInf_le_of_le (2 : ℝ) <| iInf_le_of_le (by norm_num) <| iInf_le_of_le ?_ ?_
    · rw [hm]; norm_num
    · norm_num
  · refine le_iInf fun c => le_iInf fun hc => le_iInf fun hle => ?_
    rw [hm, abs_of_nonneg (by positivity), ENNReal.ofReal_le_one, inv_mul_eq_div,
      div_le_one hc] at hle
    simpa using ENNReal.ofReal_le_ofReal hle
