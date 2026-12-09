/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StackerCraneDefs

namespace MetaMathlibExt.Complexity.NPComplete.StackerCrane

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : StackerCraneInstance) :
    stackerCraneDec (bitEncode i) = true ↔ WellFormed i ∧ StackerCraneFeasible i := by
  simp [stackerCraneDec, bitDecode_bitEncode]

/-- The moves list the directed edges first, then each undirected edge in both directions. -/
example : moves (2, [(0, 1, 5)], [(0, 1, 7)], 1) = [(0, 1, 5), (0, 1, 7), (1, 0, 7)] := rfl

/-- The arc `0 → 1` and the edge `0 - 1`, both of length one, with bound two. -/
private abbrev yes : StackerCraneInstance := (2, [(0, 1, 1)], [(0, 1, 1)], 2)

/-- The arc-and-edge instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- Taking the arc and then the edge back closes a cycle of length two. -/
private theorem yes_feasible : StackerCraneFeasible yes :=
  ⟨[⟨0, by decide⟩, ⟨2, by decide⟩], by decide, by decide, by decide⟩

/-- The arc-and-edge instance is accepted. -/
example : stackerCraneDec (bitEncode yes) = true := by
  simp [stackerCraneDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- The same graph with bound one. -/
private abbrev no : StackerCraneInstance := (2, [(0, 1, 1)], [(0, 1, 1)], 1)

/-- The instance with bound one is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

/-- Every move of the instance with bound one has length one. -/
private theorem no_unit : ∀ m : Fin (moves no).length, ((moves no)[m]).2.2 = 1 := by decide

/-- The arc alone does not close up, and two unit moves exceed the bound one. -/
private theorem no_not_feasible : ¬ StackerCraneFeasible no := by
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

/-- The instance with bound one is rejected although it is well formed. -/
example : stackerCraneDec (bitEncode no) = false := by
  simp [stackerCraneDec, bitDecode_bitEncode, no_not_feasible]

/-- A loop arc `0 → 0` of length zero, with bound one. -/
private abbrev loop : StackerCraneInstance := (1, [(0, 0, 0)], [], 1)

/-- The loop alone is a closed walk covering the arc. -/
private theorem loop_feasible : StackerCraneFeasible loop :=
  ⟨[⟨0, by decide⟩], by decide, by decide, by decide⟩

/-- A loop makes the instance malformed. -/
private theorem loop_not_wellFormed : ¬ WellFormed loop := by unfold WellFormed; decide

/-- Well-formedness matters: the feasible loop instance is rejected. -/
example : stackerCraneDec (bitEncode loop) = false := by
  simp [stackerCraneDec, bitDecode_bitEncode, loop_not_wellFormed]

/-- Without arcs the empty walk is feasible even for bound zero, which is malformed. -/
example : StackerCraneFeasible (2, [], [(0, 1, 1)], 0) ∧
    ¬ WellFormed (2, [], [(0, 1, 1)], 0) :=
  ⟨⟨[], by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: an undirected edge listed in both directions. -/
example : ¬ WellFormed (2, [], [(0, 1, 1), (1, 0, 1)], 1) := by unfold WellFormed; decide

/-- Malformed: a repeated arc. -/
example : ¬ WellFormed (2, [(0, 1, 1), (0, 1, 2)], [], 1) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : stackerCraneDec [true] = false := by
  have h : bitDecode (α := StackerCraneInstance) [true] = none := rfl
  simp [stackerCraneDec, h]

end MetaMathlibExt.Complexity.NPComplete.StackerCrane
