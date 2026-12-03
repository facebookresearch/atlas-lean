/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.OnlineNormalizer
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the online softmax normalizer -/

public section

namespace CSLibExtTest.MachineLearning.Attention.OnlineNormalizerTests

open Cslib.MachineLearning Cslib.MachineLearning.OnlineNormalizer

-- A negative singleton starts at its score, not at zero, and has unit mass.
example : scan (![-5] : Fin 1 → ℝ) 0 = ⟨-5, 1⟩ := rfl

/-- A tied prefix counts both positions; any later score is irrelevant. -/
theorem tiedPrefix (later : ℝ) :
    scan (![-3, -3, later] : Fin 3 → ℝ) 1 = ⟨-3, 2⟩ := by
  change step ⟨-3, 1⟩ (-3) = _
  norm_num [step]

-- A new record rescales *both* old contributions before adding its own unit mass.
example : scan (![-3, -3, -1] : Fin 3 → ℝ) 2 = ⟨-1, 2 * Real.exp (-2) + 1⟩ := by
  change step (step ⟨-3, 1⟩ (-3)) (-1) = _
  norm_num [step, max_def]

-- A smaller score does not rescale old mass; its own contribution is not one.
example : scan (![-1, -3] : Fin 2 → ℝ) 1 = ⟨-1, 1 + Real.exp (-2)⟩ := by
  change step ⟨-1, 1⟩ (-3) = _
  norm_num [step, max_def]

-- Both tied positions receive weight 1/2, even if the next input is a strict record.
example (j : Fin 2) :
    let x : Fin 3 → ℝ := ![-3, -3, 100]
    let s := scan x 1
    Real.exp (x j.castSucc - s.maxScore) / s.denom = 1 / 2 := by
  dsimp only
  rw [tiedPrefix]
  fin_cases j <;> norm_num

-- The output weights of an arbitrary nonempty prefix sum to one (not the suffix's weights).
example {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (∑ j : Fin (k.val + 1), Real.exp (x (Fin.castLE k.isLt j) - (scan x k).maxScore) /
      (scan x k).denom) = 1 := by
  simp_rw [weight_eq_softmax]
  exact sum_softmax _

-- At the last position the pointwise bridge needs no reindexing or extra hypotheses.
example {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    let s := scan x (Fin.last n)
    Real.exp (x j - s.maxScore) / s.denom = Real.softmax x j :=
  (scan_correct x).2.2 j

end CSLibExtTest.MachineLearning.Attention.OnlineNormalizerTests
