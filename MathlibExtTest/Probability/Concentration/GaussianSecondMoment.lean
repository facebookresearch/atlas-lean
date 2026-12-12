/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.GaussianSecondMoment
import Mathlib.Tactic.NormNum

/-! # Tail events at concrete thresholds for empirical second moments -/

@[expose] public section

open ProbabilityTheory MeasureTheory

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (fun z : ℝ => z ^ 2) μ (gaussianReal 0 1))
    {k : ℕ} (hk : 0 < k) :
    μ.real {ω | 2 ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, X i ω} ≤
      Real.exp (-(k : ℝ) * ((1 - Real.log 2) / 2)) := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, sub_nonneg] using
    empirical_gaussian_square_tail X hm hi hd (s := 2) (by norm_num) hk

example : ((1 : ℝ) - 1 - Real.log 1) / 2 = 0 := by simp

example : 0 < ((1 / 2 : ℝ) - 1 - Real.log (1 / 2)) / 2 := by
  linarith [Real.log_lt_sub_one_of_pos (x := 1 / 2) (by norm_num) (by norm_num)]
