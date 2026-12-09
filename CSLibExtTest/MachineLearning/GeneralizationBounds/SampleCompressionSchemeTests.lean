/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.SampleCompressionScheme
import Mathlib.Tactic.NormNum

/-! # Regressions for the sample compression scheme bound -/

open MeasureTheory Set

namespace CSLibExt.MachineLearning.GeneralizationBounds

private noncomputable def schemeLoss (h z : Bool) : ℝ := if h = z then 0 else 1

-- A scheme that keeps the first example and predicts it: zero validation loss gives a bound
-- strictly below the trivial bound of one, without assuming the compression map measurable.
example : ∃ G : Set (Fin 128 → Bool), MeasurableSet G ∧
    1 / 2 ≤ (Measure.pi fun _ : Fin 128 => Measure.dirac false).real G ∧
    ∀ S ∈ G,
      compressionValidationRisk schemeLoss (fun _ : Fin 1 => (0 : Fin 128)) S (S 0) = 0 →
        risk schemeLoss (Measure.dirac false) (S 0) ≤ 1 / 2 := by
  have hloss (h z : Bool) : schemeLoss h z ∈ Icc (0 : ℝ) 1 := by
    by_cases he : h = z <;> simp [schemeLoss, he]
  obtain ⟨G, hG, hprob, hbound⟩ := sampleCompressionScheme_generalization
    (Measure.dirac false) (m := 128) (k := 1) (by decide) (by decide) schemeLoss hloss
    (fun _ _ => 0) (fun t => t 0) (Measurable.of_discrete) (δ := 1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨G, hG, by linarith only [hprob], ?_⟩
  intro S hS hzero
  refine ((hbound S hS).2 hzero).trans ?_
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : ((128 : ℕ) : ℝ) / (1 / 2) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
  rw [he, Real.log_pow]
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul]
  linarith only [hlog]

end CSLibExt.MachineLearning.GeneralizationBounds
