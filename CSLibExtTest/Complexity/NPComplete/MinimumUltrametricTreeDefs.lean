/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumUltrametricTreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumUltrametricTreeInstance) :
    minimumUltrametricTreeDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumUltrametricTreeFeasible i := by
  simp [minimumUltrametricTreeDec, bitDecode_bitEncode]

/-- `entry` reads row `a`, column `b`, and is `0` outside the matrix. -/
example :
    entry (([[0, 3], [3, 0]], 1) : MinimumUltrametricTreeInstance) 0 1 = 3 ∧
      entry (([[0, 3], [3, 0]], 1) : MinimumUltrametricTreeInstance) 1 1 = 0 ∧
        entry (([[0, 3], [3, 0]], 1) : MinimumUltrametricTreeInstance) 2 0 = 0 ∧
          entry (([[0, 3], [3, 0]], 1) : MinimumUltrametricTreeInstance) 0 5 = 0 := by decide

/-- A single species is a one-leaf tree of weight `0`. -/
example :
    minimumUltrametricTreeDec (bitEncode (([[0]], 0) : MinimumUltrametricTreeInstance)) = true := by
  have : Subsingleton (Fin ([[0]] : List (List ℕ)).length) := inferInstanceAs (Subsingleton (Fin 1))
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {Finset.univ}, fun _ => 0, id,
    ⟨by simp, by simp, fun x _ => by simp; exact Subsingleton.elim _ _,
      by simp⟩, fun _ => rfl, by simp, by simp,
    fun x y hxy => absurd (Subsingleton.elim x y) hxy, by simp⟩

/-- A matrix that is not symmetric is malformed. -/
example :
    minimumUltrametricTreeDec
        (bitEncode (([[0, 1], [2, 0]], 5) : MinimumUltrametricTreeInstance)) = false := by
  have hw : ¬ WellFormed (([[0, 1], [2, 0]], 5) : MinimumUltrametricTreeInstance) := by
    unfold WellFormed; decide
  simp [minimumUltrametricTreeDec, bitDecode_bitEncode, hw]

/-- A ragged matrix, a nonzero diagonal entry, and a violated triangle inequality are malformed. -/
example : ¬ WellFormed (([[0, 1], [1]], 5) : MinimumUltrametricTreeInstance) ∧
    ¬ WellFormed (([[1]], 5) : MinimumUltrametricTreeInstance) ∧
      ¬ WellFormed (([[0, 1, 5], [1, 0, 1], [5, 1, 0]], 5) : MinimumUltrametricTreeInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumUltrametricTreeDec [true] = false := by
  have h : bitDecode (α := MinimumUltrametricTreeInstance) [true] = none := rfl
  simp [minimumUltrametricTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree
