/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolutionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumWeightAndOrGraphSolutionInstance) :
    minimumWeightAndOrGraphSolutionDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumWeightAndOrGraphSolutionFeasible i := by
  simp [minimumWeightAndOrGraphSolutionDec, bitDecode_bitEncode]

/-- A lone or-vertex `s` with no arcs is a solution of weight `0`. -/
example :
    minimumWeightAndOrGraphSolutionDec
        (bitEncode ((1, 0, [], [false], 1) : MinimumWeightAndOrGraphSolutionInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, by simp, by simp, ⟨id, by simp⟩, by decide, rfl,
    by decide⟩, {0}, ∅, by simp, by simp, by simp, ?_, ?_, by simp⟩
  · intro v hv hf
    simp at hv
    simp [hv] at hf
  · intro v _ _ ⟨a, ha, _⟩
    simp at ha

/-- An and-vertex `s` must use its arc of weight `2`, which exceeds the bound `1`. -/
example :
    WellFormed ((2, 0, [(0, 1, 2)], [true, false], 1) : MinimumWeightAndOrGraphSolutionInstance) ∧
      minimumWeightAndOrGraphSolutionDec (bitEncode
        ((2, 0, [(0, 1, 2)], [true, false], 1) : MinimumWeightAndOrGraphSolutionInstance)) =
          false := by
  have hw : WellFormed
      ((2, 0, [(0, 1, 2)], [true, false], 1) : MinimumWeightAndOrGraphSolutionInstance) :=
    ⟨by decide, by decide, by decide, ⟨id, by simp⟩, by decide, rfl, by decide⟩
  have hf : ¬ MinimumWeightAndOrGraphSolutionFeasible
      ((2, 0, [(0, 1, 2)], [true, false], 1) : MinimumWeightAndOrGraphSolutionInstance) := by
    rintro ⟨V', A', hs, -, -, hand, -, hK⟩
    have h0 : 0 ∈ A' := hand 0 hs rfl 0 (by decide) rfl
    have := Finset.single_le_sum (f := fun k =>
      (([(0, 1, 2)] : List (ℕ × ℕ × ℕ)).getD k (0, 0, 0)).2.2) (fun _ _ => Nat.zero_le _) h0
    simp at this hK
    omega
  exact ⟨hw, by simp [minimumWeightAndOrGraphSolutionDec, bitDecode_bitEncode, hw, hf]⟩

/-- A second vertex of in-degree `0` besides `s` is malformed. -/
example :
    minimumWeightAndOrGraphSolutionDec
        (bitEncode ((2, 0, [], [false, false], 1) : MinimumWeightAndOrGraphSolutionInstance)) =
          false := by
  have hw : ¬ WellFormed ((2, 0, [], [false, false], 1) : MinimumWeightAndOrGraphSolutionInstance) :=
    fun h => absurd ((h.2.2.2.2.1 1 (by decide)).1 (by simp)) (by decide)
  simp [minimumWeightAndOrGraphSolutionDec, bitDecode_bitEncode, hw]

/-- A cycle `0 → 1 → 0` is malformed: no height function increases along both arcs. -/
example :
    ¬ WellFormed ((2, 0, [(0, 1, 1), (1, 0, 1)], [false, false], 1) :
      MinimumWeightAndOrGraphSolutionInstance) := by
  rintro ⟨-, -, -, ⟨h, hh⟩, -⟩
  have h1 := hh _ (List.mem_cons_self ..)
  have h2 := hh _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only at h1 h2
  omega

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumWeightAndOrGraphSolutionDec [true] = false := by
  have h : bitDecode (α := MinimumWeightAndOrGraphSolutionInstance) [true] = none := rfl
  simp [minimumWeightAndOrGraphSolutionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightAndOrGraphSolution
