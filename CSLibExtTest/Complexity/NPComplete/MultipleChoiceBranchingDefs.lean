/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultipleChoiceBranchingInstance) :
    multipleChoiceBranchingDec (bitEncode i) = true ↔ WellFormed i ∧ MultipleChoiceBranchingFeasible i := by
  simp [multipleChoiceBranchingDec, bitDecode_bitEncode]

/-- Over the single arc `0 → 1`, every chain of arcs is one arc. -/
private theorem transGen_single {a b : ℕ}
    (h : Relation.TransGen (fun x y => ∃ c ∈ [((0 : ℕ), (1 : ℕ), (1 : ℕ), (0 : ℕ))], c.1 = x ∧
      c.2.1 = y) a b) : a = 0 ∧ b = 1 := by
  induction h with
  | single h =>
    obtain ⟨c, hc, rfl, rfl⟩ := h
    simp at hc
    simp [hc]
  | tail _ h ih =>
    obtain ⟨c, hc, h1, rfl⟩ := h
    simp at hc
    subst hc
    simp at h1
    omega

/-- The arc `0 → 1` of weight `1` is a branching meeting `K = 1`. -/
example :
    multipleChoiceBranchingDec
        (bitEncode ((2, [(0, 1, 1, 0)], 1) : MultipleChoiceBranchingInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(0, 1, 1, 0)], List.Sublist.refl _,
    by simp, by simp, fun v h => ?_, by simp⟩
  have := transGen_single h
  omega

/-- The only arc weighs `1`, below `K = 2`. -/
example :
    WellFormed ((2, [(0, 1, 1, 0)], 2) : MultipleChoiceBranchingInstance) ∧
      multipleChoiceBranchingDec
        (bitEncode ((2, [(0, 1, 1, 0)], 2) : MultipleChoiceBranchingInstance)) = false := by
  have hf : ¬ MultipleChoiceBranchingFeasible
      ((2, [(0, 1, 1, 0)], 2) : MultipleChoiceBranchingInstance) := by
    rintro ⟨A', hA', hK, -⟩
    rcases List.sublist_singleton.1 hA' with rfl | rfl <;> simp at hK
  exact ⟨by unfold WellFormed; decide,
    by simp [multipleChoiceBranchingDec, bitDecode_bitEncode, hf]⟩

/-- An arc of weight `0`, a self-loop, and the bound `0` are malformed. -/
example :
    multipleChoiceBranchingDec
        (bitEncode ((2, [(0, 1, 0, 0)], 1) : MultipleChoiceBranchingInstance)) = false ∧
      ¬ WellFormed ((2, [(1, 1, 1, 0)], 1) : MultipleChoiceBranchingInstance) ∧
        ¬ WellFormed ((2, [(0, 1, 1, 0)], 0) : MultipleChoiceBranchingInstance) := by
  have hw : ¬ WellFormed ((2, [(0, 1, 0, 0)], 1) : MultipleChoiceBranchingInstance) := by
    unfold WellFormed; decide
  exact ⟨by simp [multipleChoiceBranchingDec, bitDecode_bitEncode, hw],
    by unfold WellFormed; decide, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleChoiceBranchingDec [true] = false := by
  have h : bitDecode (α := MultipleChoiceBranchingInstance) [true] = none := rfl
  simp [multipleChoiceBranchingDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching
