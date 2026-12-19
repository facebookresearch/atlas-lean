/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.Statistics.GoodToulmin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The Good–Toulmin horizon on either side of one -/

noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.GoodToulmin Filter Topology Finset
open scoped NNReal
namespace MathlibExtTest.Probability.GoodToulmin

-- Two old counts give prediction 2 - 4. Only the previously empty label is new.
example : predictionError 2 (![(2, 0), (0, 1), (1, 0)] : Fin 3 → ℕ × ℕ) = -3 := by
  simp only [predictionError, Fin.sum_univ_succ]; norm_num

-- At equal exposures the sharp worst-case MSE is exactly twice the first exposure.
example (n : ℝ≥0) (hn : 0 < n) :
    IsLUB {v : ℝ | ∃ (k : ℕ) (q : Fin k → ℝ≥0), ∑ i, q i = n ∧
      v = ∫ c, (predictionError 1 c) ^ 2 ∂(Measure.pi fun i ↦
        (poissonMeasure (q i)).prod (poissonMeasure (q i)))} (2 * n) := by
  have h := isLUB_poisson_risks 1 n hn
  have hle : 1 - Real.exp (-(2 * (n : ℝ))) ≤ n * 2 := by
    linarith [Real.add_one_le_exp (-(2 * (n : ℝ)))]
  norm_num at h; rw [max_eq_left hle, mul_comm (n : ℝ) 2] at h; exact h

-- A single label suffices for instability past the horizon, even after normalizing by
-- the square of the expected follow-up size.
example (t : ℝ≥0) (ht : 1 < t) :
    Tendsto (fun n : ℕ ↦ (∫ c, (predictionError t c) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦
      (poissonMeasure n).prod (poissonMeasure (t * n)))) / (((n : ℝ) * t) ^ 2)) atTop atTop := by
  let a := (t : ℝ) ^ 2 - 1
  let b := -(1 + (t : ℝ))
  let risk (n : ℕ) := ∫ c, (predictionError t c) ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦
    (poissonMeasure n).prod (poissonMeasure (t * n)))
  have form (n : ℕ) : risk n = Real.exp (a * n) - Real.exp (b * n) := by
    simpa only [risk, R, batch, w, a, b, Fin.sum_univ_one, NNReal.coe_natCast] using
      (eval t (fun _ : Fin 1 ↦ (n : ℝ≥0)))
  have ha : 0 < a := by dsimp [a]; have hh : 1 < (t : ℝ) := ht; nlinarith [sq_nonneg ((t : ℝ) - 1)]
  have hpos : 0 < (t : ℝ) := zero_lt_one.trans ht
  have htop := (tendsto_exp_mul_div_rpow_atTop 2 a ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ ↦ Real.exp (b * n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hb : b ≤ 0 := by dsimp [b]; linarith
    apply squeeze_zero (fun n ↦ by positivity) (fun n ↦ div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg n))) (sq_nonneg _))
      (tendsto_const_nhds.div_atTop hd)
  have H := (htop.atTop_add hsmall.neg).atTop_mul_const (inv_pos.2 (sq_pos_of_pos hpos))
  apply H.congr; intro n
  change (Real.exp (a * n) / (n : ℝ) ^ (2 : ℝ) + -(Real.exp (b * n) / (n : ℝ) ^ 2)) * ((t : ℝ) ^ 2)⁻¹ =
    risk n / _
  rw [form, mul_pow, Real.rpow_two]; ring

end MathlibExtTest.Probability.GoodToulmin
