/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InequivalenceProgramsAssignmentsDefs

namespace MetaMathlibExt.Complexity.NPComplete.InequivalenceProgramsAssignments

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : InequivalenceProgramsAssignmentsInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : InequivalenceProgramsAssignmentsInstance) :
    inequivalenceProgramsAssignmentsDec (bitEncode i) = true ↔
      WellFormed i ∧ InequivalenceProgramsAssignmentsFeasible i := by
  simp [inequivalenceProgramsAssignmentsDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : InequivalenceProgramsAssignmentsInstance)
    (h : ¬ WellFormed i) : inequivalenceProgramsAssignmentsDec (bitEncode i) = false := by
  simp [inequivalenceProgramsAssignmentsDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : inequivalenceProgramsAssignmentsDec [true] = false := by
  have h : bitDecode (α := InequivalenceProgramsAssignmentsInstance) [true] = none := rfl
  simp [inequivalenceProgramsAssignmentsDec, h]

/-- `run` executes `x₀ ← if x₁ = x₂ then x₃ else x₄` left to right: with `x₁ = x₁` the first
branch copies `x₂`, and a second assignment sees the updated store. -/
example : run [(0, 1, 1, 2, 3)] (fun j => j) 0 = 2 := by decide

example : run [(0, 1, 2, 2, 3)] (fun j => j) 0 = 3 := by decide

example : run [(0, 1, 1, 2, 3), (1, 0, 0, 0, 0)] (fun j => j) 1 = 2 := by decide

/-- Unassigned variables keep their initial values. -/
example : run [] (fun j => j) 5 = 5 := rfl

/-- `x₀ ← x₁` against the empty program differs at `x₀` when `x₀ = 0` and `x₁ = 1`. -/
example : inequivalenceProgramsAssignmentsDec (enc (2, [(0, 0, 0, 1, 1)], [], 2)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, id, 0, by decide⟩

/-- A program is equivalent to itself. -/
example : ¬ InequivalenceProgramsAssignmentsFeasible
    (1, [(0, 0, 0, 0, 0)], [(0, 0, 0, 0, 0)], 2) :=
  fun ⟨_, _, h⟩ => h rfl

/-- An assignment naming a variable outside `X` is malformed, so the instance is rejected. -/
example : inequivalenceProgramsAssignmentsDec (enc (1, [(0, 0, 0, 1, 1)], [], 2)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.InequivalenceProgramsAssignments
