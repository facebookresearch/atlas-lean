/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UniformSparsestCutDefs

namespace MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2` with the bound `r = num / den`. -/
private abbrev path (num den : ℕ) : UniformSparsestCutInstance := (3, [(0, 1), (1, 2)], (num, den))

/-- One edge leaves the side `{0}` of the path. -/
example : cutSize (path 1 2) {0} = 1 := by decide

/-- Both edges leave the side `{1}`. -/
example : cutSize (path 1 2) {1} = 2 := by decide

/-- An edge counts only when exactly one end is in the side: no edge leaves `{0, 1, 2}`. -/
example : cutSize (path 1 2) {0, 1, 2} = 0 := by decide

/-- The side `{0}` has sparsity `1 / (1 · 2) = 1/2`, so the path meets the bound `1/2`. -/
example : uniformSparsestCutDec (bitEncode (path 1 2)) = true := by
  have hw : WellFormed (path 1 2) := by unfold WellFormed; decide
  have hf : UniformSparsestCutFeasible (path 1 2) :=
    ⟨{0}, by decide, by decide, by decide, by decide⟩
  simp [uniformSparsestCutDec, bitDecode_bitEncode, hw, hf]

/-- Every side of the path has sparsity at least `1/2`, so the bound `1/3` is not met. -/
example : WellFormed (path 1 3) ∧ uniformSparsestCutDec (bitEncode (path 1 3)) = false := by
  have hw : WellFormed (path 1 3) := by unfold WellFormed; decide
  have hf : ¬ UniformSparsestCutFeasible (path 1 3) := by
    rintro ⟨S, hS, h0, h1, h⟩
    have hmem : S ∈ (Finset.range 3).powerset :=
      Finset.mem_powerset.2 fun v hv => Finset.mem_range.2 (hS v hv)
    have key : ∀ S ∈ (Finset.range 3).powerset, 0 < S.card → S.card < 3 →
        ¬ cutSize (path 1 3) S * 3 ≤ 1 * (S.card * (3 - S.card)) := by decide
    exact key S hmem h0 h1 h
  exact ⟨hw, by simp [uniformSparsestCutDec, bitDecode_bitEncode, hf]⟩

/-- The side must be nonempty and miss a vertex: one vertex has no admissible side, although
the empty side cuts no edge. -/
example : ¬ UniformSparsestCutFeasible ((1, [], (1, 1)) : UniformSparsestCutInstance) := by
  rintro ⟨S, -, h0, h1, -⟩
  change S.card < 1 at h1
  omega

/-- The bound must be positive. -/
example : ¬ WellFormed (path 0 1) := by unfold WellFormed; decide

/-- The denominator must be positive. -/
example : ¬ WellFormed (path 1 0) := by unfold WellFormed; decide

/-- A repeated edge is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], (1, 1)) : UniformSparsestCutInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : uniformSparsestCutDec [true] = false := by
  have h : bitDecode (α := UniformSparsestCutInstance) [true] = none := rfl
  simp [uniformSparsestCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
