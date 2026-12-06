/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CapacityAssignmentDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CapacityAssignment

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Capacities `1, 2`; one link costing `(1, 3)` at capacity `1` and `(2, 1)` at capacity `2`;
cost bound `c` and delay bound `d`. -/
private abbrev link (c d : ℕ) : CapacityAssignmentInstance := ([1, 2], [[(1, 3), (2, 1)]], c, d)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : CapacityAssignmentInstance) :
    capacityAssignmentDec (bitEncode i) = true ↔ WellFormed i ∧ CapacityAssignmentFeasible i := by
  simp [capacityAssignmentDec, bitDecode_bitEncode]

/-- `entry` reads a missing cost and delay pair as `(0, 0)`. -/
example : entry (link 2 1) 0 1 = (2, 1) ∧ entry (link 2 1) 0 2 = (0, 0) ∧
    entry (link 2 1) 1 0 = (0, 0) := by
  decide

/-- Taking capacity `2` costs `2` with delay `1`. -/
private theorem link21_feasible : CapacityAssignmentFeasible (link 2 1) :=
  ⟨fun _ => 1, by decide, by decide⟩

/-- The decision problem accepts the link with cost bound `2` and delay bound `1`. -/
example : capacityAssignmentDec (bitEncode (link 2 1)) = true := by
  have hw : WellFormed (link 2 1) := by unfold WellFormed entry; decide
  simp [capacityAssignmentDec, bitDecode_bitEncode, hw, link21_feasible]

/-- Capacity `1` is too slow for delay `2`, and capacity `2` too costly for cost `1`. -/
private theorem link12_infeasible : ¬ CapacityAssignmentFeasible (link 1 2) := by
  rintro ⟨σ, hc, hd⟩
  change (∑ x : Fin 1, (entry (link 1 2) x (σ x : Fin 2)).1) ≤ 1 at hc
  change (∑ x : Fin 1, (entry (link 1 2) x (σ x : Fin 2)).2) ≤ 2 at hd
  rw [Fin.sum_univ_one] at hc hd
  have key : ∀ x : Fin 2, ¬ ((entry (link 1 2) 0 x).1 ≤ 1 ∧ (entry (link 1 2) 0 x).2 ≤ 2) := by
    decide
  exact key _ ⟨hc, hd⟩

/-- The decision problem rejects the well-formed link with cost bound `1` and delay bound `2`. -/
example : WellFormed (link 1 2) ∧ capacityAssignmentDec (bitEncode (link 1 2)) = false := by
  refine ⟨by unfold WellFormed entry; decide, ?_⟩
  simp [capacityAssignmentDec, bitDecode_bitEncode, link12_infeasible]

/-- A larger capacity that costs less breaks the monotone tables but is feasible on its own. -/
private theorem cheaper_feasible :
    CapacityAssignmentFeasible (([1, 2], [[(2, 1), (1, 3)]], 1, 3) : CapacityAssignmentInstance) :=
  ⟨fun _ => 1, by decide, by decide⟩

/-- Well-formedness requires cost to grow with capacity, so the decision problem rejects it. -/
example : ¬ WellFormed (([1, 2], [[(2, 1), (1, 3)]], 1, 3) : CapacityAssignmentInstance) ∧
    capacityAssignmentDec
      (bitEncode (([1, 2], [[(2, 1), (1, 3)]], 1, 3) : CapacityAssignmentInstance)) = false := by
  have hw : ¬ WellFormed (([1, 2], [[(2, 1), (1, 3)]], 1, 3) : CapacityAssignmentInstance) := by
    unfold WellFormed entry; decide
  exact ⟨hw, by simp [capacityAssignmentDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a repeated capacity, a row of the wrong length, and the cost bound `0`. -/
example : ¬ WellFormed (([1, 1], [[(1, 1), (1, 1)]], 1, 1) : CapacityAssignmentInstance) ∧
    ¬ WellFormed (([1, 2], [[(1, 1)]], 1, 1) : CapacityAssignmentInstance) ∧
    ¬ WellFormed (link 0 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed entry; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : capacityAssignmentDec [true] = false := by
  have h : bitDecode (α := CapacityAssignmentInstance) [true] = none := rfl
  simp [capacityAssignmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.CapacityAssignment
