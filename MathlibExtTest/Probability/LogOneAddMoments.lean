/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogOneAddMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The contraction behind the variance bounds -/

example : |Real.log (1 + 3) - Real.log (1 + 1)| ≤ |(3 : ℝ) - 1| :=
  Real.abs_log_one_add_sub_log_one_add_le (by norm_num) (by norm_num)

example : |Real.log (1 + 3) - Real.log (1 + 1)| < |(3 : ℝ) - 1| :=
  Real.abs_log_one_add_sub_log_one_add_lt (by norm_num) (by norm_num) (by norm_num)

/-! ### Poisson counts -/

-- For a Poisson count of mean `1`, the variance of `log (1 + N)` is positive and at most
-- `1 + log 2 ^ 2`.
example : 0 < Var[fun n : ℕ => Real.log (1 + n); poissonMeasure 1] :=
  variance_log_one_add_poissonMeasure_pos one_pos

example : Var[fun n : ℕ => Real.log (1 + n); poissonMeasure 1] ≤ 1 + Real.log 2 ^ 2 := by
  have := variance_log_one_add_poissonMeasure_le 1
  norm_num at this
  linarith

/-! ### Skewness: a two-point law, where the comparison is an equality -/

-- A fair coin on `Bool`, and `X` the indicator of `true`.
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [coin, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def X : Bool → ℝ := fun b => if b then 1 else 0

-- `X` and `log (1 + X)` are both symmetric two-point variables: both skewnesses are `0`.
example : skewness X coin = 0 := by
  simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, integral_coin, X]
  norm_num

example : skewness (fun b => Real.log (1 + X b)) coin = 0 := by
  simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, integral_coin, X]
  norm_num
  ring_nf
  simp

/-! ### Skewness: a three-point law, where the comparison is strict -/

-- A uniform law on three points; the identity `Fin 3 → ℝ` takes three values, so
-- `skewness_log_one_add_lt` applies.
private noncomputable def die : Measure (Fin 3) :=
  (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private instance : IsProbabilityMeasure die := ⟨by
  simp only [die, smul_apply, add_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

example : skewness (fun i : Fin 3 => Real.log (1 + ((i : ℕ) : ℝ))) die <
    skewness (fun i : Fin 3 => ((i : ℕ) : ℝ)) die := by
  refine skewness_log_one_add_lt MemLp.of_discrete
    (Filter.Eventually.of_forall fun i => Nat.cast_nonneg _) fun a b hab => ?_
  rw [ae_iff_of_countable] at hab
  have hpos (i : Fin 3) : die {i} ≠ 0 := by
    simp only [die, smul_apply, add_apply, smul_eq_mul]
    fin_cases i <;> simp
  have h0 := hab 0 (hpos 0)
  have h1 := hab 1 (hpos 1)
  have h2 := hab 2 (hpos 2)
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
