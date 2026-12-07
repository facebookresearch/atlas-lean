/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StackerCraneUnitLengthsDefs

namespace MetaMathlibExt.Complexity.NPComplete.StackerCraneUnitLengths

open MetaMathlibExt.Complexity.NPComplete.StackerCrane (StackerCraneInstance moves)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : StackerCraneInstance) :
    stackerCraneUnitLengthsDec (bitEncode i) = true ↔
      WellFormed i ∧ StackerCrane.StackerCraneFeasible i := by
  simp [stackerCraneUnitLengthsDec, bitDecode_bitEncode]

/-- The arc `0 → 1` and the edge `0 - 1`, both of length one, with bound two. -/
private abbrev yes : StackerCraneInstance := (2, [(0, 1, 1)], [(0, 1, 1)], 2)

/-- The unit-length arc-and-edge instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by
  unfold WellFormed StackerCrane.WellFormed; decide

/-- Taking the arc and then the edge back closes a cycle of length two. -/
private theorem yes_feasible : StackerCrane.StackerCraneFeasible yes :=
  ⟨[⟨0, by decide⟩, ⟨2, by decide⟩], by decide, by decide, by decide⟩

/-- The unit-length instance is accepted. -/
example : stackerCraneUnitLengthsDec (bitEncode yes) = true := by
  simp [stackerCraneUnitLengthsDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- The same graph with bound one. -/
private abbrev no : StackerCraneInstance := (2, [(0, 1, 1)], [(0, 1, 1)], 1)

/-- Every move of the instance with bound one has length one. -/
private theorem no_unit : ∀ m : Fin (moves no).length, ((moves no)[m]).2.2 = 1 := by decide

/-- The arc alone does not close up, and two unit moves exceed the bound one. -/
private theorem no_not_feasible : ¬ StackerCrane.StackerCraneFeasible no := by
  rintro ⟨c, hcyc, hcov, hsum⟩
  have h0 := hcov ⟨0, by decide⟩ (by decide)
  simp only [no_unit, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hsum
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp
    (le_antisymm hsum (List.length_pos_of_mem h0))
  rw [List.mem_singleton] at h0
  subst h0
  have h := hcyc 0 (by simp)
  revert h
  decide

/-- The instance with bound one is well formed but rejected. -/
example : WellFormed no ∧ stackerCraneUnitLengthsDec (bitEncode no) = false :=
  ⟨by unfold WellFormed StackerCrane.WellFormed; decide, by
    simp [stackerCraneUnitLengthsDec, bitDecode_bitEncode, no_not_feasible]⟩

/-- The arc and edge of length two, with bound four. -/
private abbrev long : StackerCraneInstance := (2, [(0, 1, 2)], [(0, 1, 2)], 4)

/-- The cycle through the arc and back along the edge has length four. -/
private theorem long_feasible : StackerCrane.StackerCraneFeasible long :=
  ⟨[⟨0, by decide⟩, ⟨2, by decide⟩], by decide, by decide, by decide⟩

/-- Non-unit lengths make the instance malformed, though it is a well-formed STACKER-CRANE
instance. -/
private theorem long_not_wellFormed : StackerCrane.WellFormed long ∧ ¬ WellFormed long :=
  ⟨by unfold StackerCrane.WellFormed; decide, by unfold WellFormed StackerCrane.WellFormed; decide⟩

/-- The unit lengths matter: the feasible instance with length-two edges is rejected. -/
example : stackerCraneUnitLengthsDec (bitEncode long) = false := by
  simp [stackerCraneUnitLengthsDec, bitDecode_bitEncode, long_not_wellFormed.2]

/-- A lone continuation bit is a truncated instance encoding. -/
example : stackerCraneUnitLengthsDec [true] = false := by
  have h : bitDecode (α := StackerCraneInstance) [true] = none := rfl
  simp [stackerCraneUnitLengthsDec, h]

end MetaMathlibExt.Complexity.NPComplete.StackerCraneUnitLengths
