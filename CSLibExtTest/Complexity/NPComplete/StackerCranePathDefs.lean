/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StackerCranePathDefs

namespace MetaMathlibExt.Complexity.NPComplete.StackerCranePath

open MetaMathlibExt.Complexity.NPComplete.StackerCrane (StackerCraneInstance moves)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : StackerCraneInstance) :
    stackerCranePathDec (bitEncode i) = true ↔
      StackerCrane.WellFormed i ∧ StackerCranePathFeasible i := by
  simp [stackerCranePathDec, bitDecode_bitEncode]

/-- The arc `0 → 1` of length one, with bound one. -/
private abbrev yes : StackerCraneInstance := (2, [(0, 1, 1)], [], 1)

/-- The single-arc instance is well formed. -/
private theorem yes_wellFormed : StackerCrane.WellFormed yes := by
  unfold StackerCrane.WellFormed; decide

/-- A walk need not return: the arc alone is a feasible walk of length one. -/
private theorem yes_feasible : StackerCranePathFeasible yes :=
  ⟨by decide, [⟨0, by decide⟩], fun j h => by simp at h, by decide, by decide⟩

/-- The single-arc instance is accepted. -/
example : stackerCranePathDec (bitEncode yes) = true := by
  simp [stackerCranePathDec, bitDecode_bitEncode, yes_wellFormed, yes_feasible]

/-- The arcs `0 → 1` and `1 → 0` of length one, with bound one. -/
private abbrev no : StackerCraneInstance := (2, [(0, 1, 1), (1, 0, 1)], [], 1)

/-- The two-arc instance is well formed. -/
private theorem no_wellFormed : StackerCrane.WellFormed no := by
  unfold StackerCrane.WellFormed; decide

/-- Every move of the two-arc instance has length one. -/
private theorem no_unit : ∀ m : Fin (moves no).length, ((moves no)[m]).2.2 = 1 := by decide

/-- Both arcs must be used, and two unit moves exceed the bound one. -/
private theorem no_not_feasible : ¬ StackerCranePathFeasible no := by
  rintro ⟨-, c, -, hcov, hsum⟩
  simp only [no_unit, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hsum
  have h0 := hcov ⟨0, by decide⟩ (by decide)
  have h1 := hcov ⟨1, by decide⟩ (by decide)
  rcases c with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h0
  · rw [List.mem_singleton] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  · simp at hsum

/-- The two-arc instance is rejected although it is well formed. -/
example : stackerCranePathDec (bitEncode no) = false := by
  simp [stackerCranePathDec, bitDecode_bitEncode, no_not_feasible]

/-- With no vertex there is no start vertex: the empty instance is well formed and its empty
cycle is feasible for STACKER-CRANE, yet the path version rejects it. -/
example : StackerCrane.WellFormed (0, [], [], 1) ∧
    StackerCrane.StackerCraneFeasible (0, [], [], 1) ∧
    stackerCranePathDec (bitEncode ((0, [], [], 1) : StackerCraneInstance)) = false := by
  have h : ¬ StackerCranePathFeasible (0, [], [], 1) := fun h => absurd h.1 (by decide)
  exact ⟨by unfold StackerCrane.WellFormed; decide, ⟨[], by decide, by decide, by decide⟩,
    by simp [stackerCranePathDec, bitDecode_bitEncode, h]⟩

/-- A loop arc `0 → 0` of length zero, with bound one. -/
private abbrev loop : StackerCraneInstance := (1, [(0, 0, 0)], [], 1)

/-- The loop alone is a feasible walk. -/
private theorem loop_feasible : StackerCranePathFeasible loop :=
  ⟨by decide, [⟨0, by decide⟩], fun j h => by simp at h, by decide, by decide⟩

/-- A loop makes the instance malformed. -/
private theorem loop_not_wellFormed : ¬ StackerCrane.WellFormed loop := by
  unfold StackerCrane.WellFormed; decide

/-- Well-formedness matters: the feasible loop instance is rejected. -/
example : stackerCranePathDec (bitEncode loop) = false := by
  simp [stackerCranePathDec, bitDecode_bitEncode, loop_not_wellFormed]

/-- A lone continuation bit is a truncated instance encoding. -/
example : stackerCranePathDec [true] = false := by
  have h : bitDecode (α := StackerCraneInstance) [true] = none := rfl
  simp [stackerCranePathDec, h]

end MetaMathlibExt.Complexity.NPComplete.StackerCranePath
