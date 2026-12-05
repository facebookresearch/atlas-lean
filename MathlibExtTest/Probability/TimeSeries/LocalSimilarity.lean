/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TimeSeries.LocalSimilarity
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory.LocalSimilarity

-- Zero lag, both orientations of lag one, and saturation beyond the sample length.
example : lagWindow 2 0 = {(0, 0), (1, 1)} := by decide
example : (0, 1) ∈ lagWindow 3 1 ∧ (1, 0) ∈ lagWindow 3 1 ∧
    (0, 2) ∉ lagWindow 3 1 := by decide
example : (lagWindow 3 1).card = 7 := by decide
example : (lagWindow 3 8).card = 9 := by decide

private theorem cell_one (X Y : ℕ → ℝ) : cell X Y 1 1 = max 0 (X 0 * Y 0) := by
  simpa only [cell_zero_left, zero_add] using cell_succ_succ X Y 0 0

private theorem cell_two (X Y : ℕ → ℝ) :
    cell X Y 2 2 = max 0 (max 0 (X 0 * Y 0) + X 1 * Y 1) := by
  simpa only [cell_one] using cell_succ_succ X Y 1 1

private theorem peak_two (X Y : ℕ → ℝ) :
    peak (n := 2) (by decide) 0 X Y = max (cell X Y 1 1) (cell X Y 2 2) := by
  let f (k : ℕ × ℕ) := cell X Y (k.1 + 1) (k.2 + 1)
  have pair (s : Finset (ℕ × ℕ)) (hs : s.Nonempty) (he : s = {(0, 0), (1, 1)}) :
      s.sup' hs f = max (f (0, 0)) (f (1, 1)) := by
    subst s
    simp [Finset.sup'_insert, sup_eq_max]
  exact pair (lagWindow 2 0) ⟨(0, 0), by decide⟩ (by decide)

private noncomputable def alternating (k : ℕ) : ℝ := if k = 0 then 1 else -1

-- Equal nonzero peaks: the signed score vanishes although a cell passes threshold zero.
private theorem tie_score : score (n := 2) (by decide) 0 (fun _ => 1) alternating = 0 := by
  norm_num [score, peak_two, cell_two, cell_one, alternating, Pi.neg_apply, Real.sign, max_def]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    μ {_ω : Ω | 0 < |score (n := 2) (by decide) 0 (fun _ => 1) alternating|} = 0 ∧
    μ {_ω : Ω | 0 < cell (fun _ => 1) alternating 1 1} = 1 := by
  constructor
  · simp [tie_score]
  · norm_num [cell_one, alternating, max_def]

-- Negative peak wins; normalization uses the series length, not the number of cells.
example : score (n := 2) (by decide) 0 (fun _ => 1) (fun _ => -3) = -3 := by
  norm_num [score, peak_two, cell_two, cell_one, Pi.neg_apply, Real.sign, max_def]

-- A positive winner need not give an integral normalized score.
example : score (n := 2) (by decide) 0 (fun _ => 1) (fun k => if k = 0 then 2 else 1) =
    3 / 2 := by
  norm_num [score, peak_two, cell_two, cell_one, Pi.neg_apply, Real.sign, max_def]

-- The proxy uses two tails at each of the nine cells, not additional lags beyond the square.
example (x : ℝ) (σ : {s : ℝ // 0 < s}) :
    normalTailEstimate 3 8 x σ = 18 * (1 - halfNormalCDF (x * Real.sqrt 3 / σ.val)) := by
  norm_num [normalTailEstimate, card_lagWindow]

-- Off-diagonal prefix lengths (2,1) use X₁Y₀ rather than X₀Y₁ or X₁Y₁.
example : cell (fun k => if k = 1 then 2 else 0) (fun k => if k = 0 then 3 else 0) 2 1 = 6 := by
  have h := cell_succ_succ (fun k => if k = 1 then 2 else 0)
    (fun k => if k = 0 then 3 else 0) 1 0
  norm_num [max_def] at h
  exact h
