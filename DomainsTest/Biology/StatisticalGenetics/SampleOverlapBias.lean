/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SampleOverlapBias

/-!
# Tests for the sample-overlap bias in two-sample Mendelian randomization

* a small structural model with one instrument whose errors satisfy `OverlapErrors`, with the
  strength `E(F) = 10` of the source, and the first-order bias in it for full and partial overlap;
* the relative biases `10%`, `5%`, `3%` of the source;
* the symmetry of the Type 1 error rate in the bias.
-/

open MeasureTheory
open scoped ENNReal
open Domains.Biology.StatisticalGenetics.SampleOverlapBias

namespace DomainsTest.Biology.StatisticalGenetics.SampleOverlapBias

/-- One instrument of variance `1` and effect `3 / 10`, first-stage error variance `1`, samples of
`100` participants all shared (`n = 100`) and error covariance `σ_XY = 1 / 2`: the F parameter is
`1 + 100 · 0.09 = 10`. -/
noncomputable def setting (n : ℝ) : OverlapSetting 1 where
  α := fun _ => 3 / 10
  V := fun _ => 1
  σX2 := 1
  σXY := 1 / 2
  NX := 100
  NY := 100
  n := n
  V_pos := fun _ => one_pos
  σX2_pos := one_pos
  NX_pos := by norm_num
  NY_pos := by norm_num

theorem fParam_setting (n : ℝ) : (setting n).fParam = 10 := by
  simp [OverlapSetting.fParam, OverlapSetting.geneticVariance, setting]
  norm_num

/-- The Rademacher measure on `Bool`: a fair sign. -/
noncomputable def fairCoin : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp [fairCoin, Measure.count_apply_finite]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The sign `±1` of a fair coin. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem integral_fairCoin (g : Bool → ℝ) : ∫ b, g b ∂fairCoin = (g true + g false) / 2 := by
  rw [fairCoin, integral_smul_measure, integral_count]
  simp
  ring

/-- The errors `e = sign / 10` and `f = sign / 20` of one instrument satisfy `OverlapErrors` for
`n = 100`: `Var e = 1 / 100`, `Cov (e, f) = 1 / 2000 = n σ_XY / (N_X N_Y)`. -/
theorem overlapErrors_setting :
    OverlapErrors (setting 100) fairCoin (fun _ b => sign b / 10) (fun _ b => sign b / 20) where
  integrable_e := fun _ => Integrable.of_finite
  integrable_f := fun _ => Integrable.of_finite
  integrable_ee := fun _ => Integrable.of_finite
  integrable_ef := fun _ => Integrable.of_finite
  mean_e := fun _ => by
    rw [integral_fairCoin]; simp [sign]; ring
  mean_f := fun _ => by
    rw [integral_fairCoin]; simp [sign]; ring
  second_e := fun _ => by
    rw [integral_fairCoin]; simp [sign, setting]; norm_num
  cross_ef := fun _ => by
    rw [integral_fairCoin]; simp [sign, setting]; norm_num

/-- The first-order bias of the IVW estimate under the causal null with full overlap is
`σ_XY / (σ_X² E(F)) = (1 / 2) / 10 = 1 / 20`. -/
example : firstOrderBias (setting 100) fairCoin 0 (fun _ b => sign b / 10)
    (fun _ b => sign b / 20) = 1 / 20 := by
  rw [firstOrderBias_eq (by norm_num) overlapErrors_setting, fParam_setting]
  simp [OverlapSetting.overlap, setting]
  norm_num

/-- With a positive causal effect `β = 1 / 5` the first-order bias is
`(s σ_XY / σ_X² − β) / E(F) = (1 / 2 − 1 / 5) / 10 = 3 / 100`, in the direction of the
confounded association. -/
example : firstOrderBias (setting 100) fairCoin (1 / 5) (fun _ b => sign b / 10)
    (fun _ b => sign b / 20) = 3 / 100 := by
  rw [firstOrderBias_eq (by norm_num) overlapErrors_setting, fParam_setting]
  simp [OverlapSetting.overlap, setting]
  norm_num

/-- The relative biases of the source for `E(F) = 10`. -/
example : relativeBias 1 10 = 1 / 10 ∧ relativeBias (1 / 2) 10 = 1 / 20 ∧
    relativeBias (3 / 10) 10 = 3 / 100 := by
  unfold relativeBias
  norm_num

/-- The Type 1 error rate is symmetric in the bias. -/
example (bias se : ℝ) : typeOneError (-bias) se = typeOneError bias se := by
  unfold typeOneError
  rw [neg_div]
  ring_nf

/-- The F statistic increases with `R²`. -/
example : fStatistic 1000 20 0.01 < fStatistic 1000 20 0.02 :=
  fStatistic_strictMonoOn (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num)

end DomainsTest.Biology.StatisticalGenetics.SampleOverlapBias
