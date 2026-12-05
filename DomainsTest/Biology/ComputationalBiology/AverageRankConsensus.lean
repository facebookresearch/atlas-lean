/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.AverageRankConsensus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the average-rank consensus of ranked network predictions
-/

open Domains.Biology.ComputationalBiology.AverageRankConsensus Finset

/-! Two methods rank four candidate edges and submit lists of length `K = 2`. Method `0` has the
distinct confidences `4, 3, 2, 1`, so it submits the list `[0, 1]`. Method `1` submits the list
`[1, 2]`, given by the confidences `0, 2, 1, 0`, which tie the two edges it leaves out. -/

local notation "s₀" => (![![4, 3, 2, 1], ![0, 2, 1, 0]] : Fin 2 → Fin 4 → ℕ)

/-- Method `0` assigns the ranks `1, 2, 3, 3` and method `1` the ranks `3, 1, 2, 3`: the listed
edges get their positions and the others the common rank `K + 1 = 3`, even edge `2`, which method
`0` holds more confident than edge `3`. -/
example : (fun j e ↦ min (#{e' | s₀ j e < s₀ j e'} + 1) (2 + 1)) =
    ![![1, 2, 3, 3], ![3, 1, 2, 3]] := by
  decide

/-- The community scores are the average ranks `2, 3 / 2, 5 / 2, 3`, so the community network lists
the edges in the order `1, 0, 2, 3`. -/
example : communityScore 2 s₀ 0 = 2 ∧ communityScore 2 s₀ 1 = 3 / 2 ∧
    communityScore 2 s₀ 2 = 5 / 2 ∧ communityScore 2 s₀ 3 = 3 := by
  have h₀ : ∀ e, min (#{e' | s₀ 0 e < s₀ 0 e'} + 1) (2 + 1) = ![1, 2, 3, 3] e := by decide
  have h₁ : ∀ e, min (#{e' | s₀ 1 e < s₀ 1 e'} + 1) (2 + 1) = ![3, 1, 2, 3] e := by decide
  simp only [communityScore, Fin.sum_univ_two, Fintype.card_fin, h₀, h₁]
  norm_num

/-- Non-vacuity of the invariance theorem, with a different transformation for each method: the
logarithm, which is strictly increasing on positive confidences only, and `x ↦ 2 * x + 1`. -/
example {E : Type*} [Fintype E] (K : ℕ) (s : Fin 2 → E → ℝ) (hs : ∀ j e, 0 < s j e) :
    communityScore K (fun j ↦ ![Real.log, fun x ↦ 2 * x + 1] j ∘ s j) = communityScore K s := by
  refine communityScore_comp_of_strictMonoOn K s _ fun j ↦ ?_
  fin_cases j
  · exact Real.strictMonoOn_log.mono (Set.range_subset_iff.2 fun e ↦ hs 0 e)
  · exact fun x _ y _ hxy ↦ show 2 * x + 1 < 2 * y + 1 by linarith

/-- The transformations may change the type of the confidences: casting the natural-number
confidences of both methods to real numbers leaves every community score unchanged. -/
example : communityScore 2 (fun j ↦ (fun n : ℕ ↦ (n : ℝ)) ∘ s₀ j) = communityScore 2 s₀ :=
  communityScore_comp_of_strictMonoOn 2 s₀ _ fun _ ↦ Nat.strictMono_cast.strictMonoOn _

/-- The target order may lie in another universe than the confidences: lifting the
natural-number confidences of both methods to `ULift.{1} ℕ` leaves every community score
unchanged. -/
example : communityScore 2 (fun j ↦ ULift.up.{1} ∘ s₀ j) = communityScore 2 s₀ :=
  communityScore_comp_of_strictMonoOn 2 s₀ _ fun _ _ _ _ _ h ↦ ULift.up_lt.2 h

/-- The transformations must be strictly increasing: mapping every confidence to `0` gives every
edge the rank `1`, so edge `3`, whose community score is `3`, would score `1`. -/
example : communityScore 2 (fun j ↦ (fun _ ↦ 0) ∘ s₀ j) 3 = 1 := by
  simp only [communityScore, Fin.sum_univ_two, Fintype.card_fin, Function.comp_apply]
  norm_num

/-- The Borda order: edge `1` receives `(3 - 2) + (3 - 1) = 3` points and edge `0` receives
`(3 - 1) + (3 - 3) = 2`, so edge `1` comes before edge `0` in the community network. -/
example : communityScore 2 s₀ 1 ≤ communityScore 2 s₀ 0 :=
  (communityScore_spec 2 s₀ _ (fun _ _ ↦ rfl) 1 0).2 (by decide)

/-- With no methods, Lean's convention `0⁻¹ = 0` gives every edge the community score `0`. -/
example (K : ℕ) (s : Fin 0 → Fin 4 → ℕ) (e : Fin 4) : communityScore K s e = 0 := by
  simp [communityScore]
