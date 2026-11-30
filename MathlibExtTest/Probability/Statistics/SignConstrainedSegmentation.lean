/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SignConstrainedSegmentation
import Mathlib.Basic.Sign.Defs
import Mathlib.Tactic.NormNum

/-! # Regression tests for sign-constrained segmentation -/

open MathlibExt.Probability.Statistics.SignConstrainedSegmentation Finset

namespace MathlibExtTest.Probability.Statistics.SignConstrainedSegmentation

/-- A source-coded sample as a finite vector: this statement needs no hypothesis `n > 0`.
Extending past the last observation is only an indexing convention. -/
example {n : ℕ} (observations : Fin n → SignType) :
    let x := fun i => if h : i < n then ((observations ⟨i, h⟩ : SignType) : ℝ) else 0
    let (a, b) := ((scanCuts x n).run 0).1
    a ≤ b ∧ b ≤ n ∧ ∀ u v, u ≤ v → v ≤ n → loss x n a b ≤ loss x n u v := by
  dsimp only
  obtain ⟨hab, hbn, _, _, hmin⟩ := scanCuts_spec _ n 0
  exact ⟨hab, hbn, hmin⟩

-- Empty sample, a nonempty zero-total end, and a crossed pair.
example (x : ℕ → ℝ) : loss x 0 0 0 = 0 := by simp [loss]
example : loss (fun _ => 0) 2 1 2 = ⊤ := by norm_num [loss]
example : loss (fun _ => 0) 2 0 1 = ⊤ := by norm_num [loss]
example (x : ℕ → ℝ) : loss x 2 2 1 = ⊤ := by simp [loss]

private def separated {K : Type} [Zero K] [One K] [Neg K] : ℕ → K
  | 0 => 1
  | 2 => -1
  | _ => 0

-- A nonempty zero middle segment has cost zero and the optimal cuts are strictly separated.
example : loss separated 3 1 2 = 0 := by
  norm_num [loss, expect_eq_sum_div_card, sum_Ico_eq_sum_range, sum_range_succ, separated]
example : loss separated 3 1 1 = ((1 / 2 : ℝ) : EReal) := by
  norm_num [loss, expect_eq_sum_div_card, sum_Ico_eq_sum_range, sum_range_succ, separated]

-- Both ends have a nonintegral mean and nonzero residual; the middle has nonzero energy.
private def mixed : ℕ → ℝ
  | 0 | 2 => 1
  | 3 => -1
  | _ => 0

example : firstGain mixed 2 = ((1 / 2 : ℝ) : EReal) ∧
    lastGain mixed 5 3 = ((1 / 2 : ℝ) : EReal) ∧ loss mixed 5 2 3 = (2 : ℝ) := by
  norm_num [loss, firstGain, lastGain, endGain, expect_eq_sum_div_card, sum_Ico_eq_sum_range,
    sum_range_succ, mixed]

-- Ignoring the signs would fit both singleton means exactly, incorrectly giving zero.
example : loss (fun i => if i = 0 then -1 else 1) 2 1 1 = ⊤ ∧
    loss (fun i => if i = 0 then -1 else 1) 2 0 2 = (2 : ℝ) := by
  norm_num [loss, sum_Ico_eq_sum_range, sum_range_succ]

-- Kernel computation over exact rationals checks the actual forward/reverse scans and counter.
-- Expose the product type to the decision procedure (`StateM` runs return an `Id` value).
private abbrev result (x : ℕ → ℚ) (n reads : ℕ) : (ℕ × ℕ) × ℕ := ((scanCuts x n).run reads)

example : result separated 3 7 = ((1, 2), 13) := by decide +kernel
example : result (fun _ => 0) 0 4 = ((0, 0), 4) := by decide +kernel
example : result (fun _ => 0) 4 0 = ((0, 4), 8) := by decide +kernel
example : result (fun _ => 1) 3 0 = ((3, 3), 6) := by decide +kernel
example : result (fun _ => -1) 3 0 = ((0, 0), 6) := by decide +kernel

-- Equal positive gains at prefixes of length one and four. The scan keeps the earlier cut,
-- but the other one is a genuine minimizer as well.
private def tied {K : Type} [Zero K] [One K] : ℕ → K
  | 0 | 3 => 1
  | _ => 0

example : result tied 4 0 = ((1, 4), 8) := by decide +kernel
example : firstGain tied 1 = 1 ∧ firstGain tied 4 = 1 ∧ loss tied 4 1 4 = loss tied 4 4 4 := by
  norm_num [loss, firstGain, endGain, expect_eq_sum_div_card, sum_Ico_eq_sum_range,
    sum_range_succ, tied]

end MathlibExtTest.Probability.Statistics.SignConstrainedSegmentation
