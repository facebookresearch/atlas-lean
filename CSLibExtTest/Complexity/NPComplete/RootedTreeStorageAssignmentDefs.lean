/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RootedTreeStorageAssignmentDefs

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RootedTreeStorageAssignmentInstance) :
    rootedTreeStorageAssignmentDec (bitEncode i) = true ↔ WellFormed i ∧ RootedTreeStorageAssignmentFeasible i := by
  simp [rootedTreeStorageAssignmentDec, bitDecode_bitEncode]

/-- One element and the set `{0}`, stored on the one-vertex tree, add nothing. -/
private theorem feasible_one (K : ℕ) :
    RootedTreeStorageAssignmentFeasible ((1, [[0]], K) : RootedTreeStorageAssignmentInstance) := by
  refine ⟨fun _ => {0}, fun j x _ => by simp [Subsingleton.elim x 0], ?_, ⊥, .of_subsingleton, 0,
    fun j => ⟨0, 0, .nil, .nil, by simp, by simp⟩⟩
  simp

/-- The set `{0}` over `X = {0}` needs no added element. -/
example :
    rootedTreeStorageAssignmentDec
        (bitEncode ((1, [[0]], 1) : RootedTreeStorageAssignmentInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_one 1⟩

/-- The bound `0` is malformed, although no element needs adding. -/
example :
    RootedTreeStorageAssignmentFeasible ((1, [[0]], 0) : RootedTreeStorageAssignmentInstance) ∧
      rootedTreeStorageAssignmentDec
        (bitEncode ((1, [[0]], 0) : RootedTreeStorageAssignmentInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0]], 0) : RootedTreeStorageAssignmentInstance) := by
    unfold WellFormed; decide
  exact ⟨feasible_one 0, by simp [rootedTreeStorageAssignmentDec, bitDecode_bitEncode, hw]⟩

/-- An element outside `X`, and a repeated element, are malformed. -/
example : ¬ WellFormed ((1, [[1]], 1) : RootedTreeStorageAssignmentInstance) ∧
    ¬ WellFormed ((2, [[0, 0]], 1) : RootedTreeStorageAssignmentInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : rootedTreeStorageAssignmentDec [true] = false := by
  have h : bitDecode (α := RootedTreeStorageAssignmentInstance) [true] = none := rfl
  simp [rootedTreeStorageAssignmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.RootedTreeStorageAssignment
