/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogarithmicTailRate
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Tests for `MathlibExt.Probability.LogarithmicTailRate` -/

namespace MathlibExtTest.Probability.LogarithmicTailRate

open MeasureTheory Filter Topology MathlibExt.Probability.LogarithmicTailRate

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The scaled logarithm of a probability at a positive speed is at most `0`. -/
private lemma scaled_log_nonpos (μ : ProbabilityMeasure Ω) {b : ℝ} (hb : 0 < b) (s : Set Ω) :
    ((b : EReal))⁻¹ * ENNReal.log ((μ : Measure Ω) s) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (EReal.inv_nonneg_of_nonneg (by exact_mod_cast hb.le))
    (ENNReal.log_le_zero_iff.mpr prob_le_one)

/-- A logarithmic tail rate is nonnegative on the whole interval, `ξ` included: the scaled
log-probabilities are at most `0`, so their limits `-W x` are too. -/
example (μ : ProbabilityMeasure Ω) (X : ℕ → Ω → ℝ) (β : ℕ → ℝ) (ξ x₀ x₁ : ℝ) (W : ℝ → ℝ)
    (h : IsLogarithmicTailRate μ X β ξ x₀ x₁ W) (x : ℝ) (hx : x ∈ Set.Icc x₀ x₁) : 0 ≤ W x := by
  obtain ⟨-, hβ, -, -, -, -, -, -, hleft, hright⟩ := h
  have key : ((-W x : ℝ) : EReal) ≤ 0 := by
    rcases le_total x ξ with hxξ | hξx
    · exact le_of_tendsto' (hleft x ⟨hx.1, hxξ⟩) fun n => scaled_log_nonpos μ (hβ n) _
    · exact le_of_tendsto' (hright x ⟨hξx, hx.2⟩) fun n => scaled_log_nonpos μ (hβ n) _
  have : -W x ≤ 0 := by exact_mod_cast key
  linarith

/-- The predicate carries its setting: a logarithmic tail rate exists only for `ξ ≠ 0`. -/
example (μ : ProbabilityMeasure Ω) (X : ℕ → Ω → ℝ) (β : ℕ → ℝ) (x₀ x₁ : ℝ) (W : ℝ → ℝ) :
    ¬ IsLogarithmicTailRate μ X β 0 x₀ x₁ W :=
  fun h => h.2.2.2.2.1 rfl

end MathlibExtTest.Probability.LogarithmicTailRate
