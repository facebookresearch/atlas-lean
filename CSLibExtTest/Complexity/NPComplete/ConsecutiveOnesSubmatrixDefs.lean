/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
  (ConsecutiveBlockMinimizationInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConsecutiveBlockMinimizationInstance) :
    consecutiveOnesSubmatrixDec (bitEncode i) = true ↔
      ConsecutiveBlockMinimization.WellFormed i ∧ ConsecutiveOnesSubmatrixFeasible i := by
  simp [consecutiveOnesSubmatrixDec, bitDecode_bitEncode]

/-- The rows `110, 011, 101`: every pair of columns appears as a row. -/
private abbrev tri (K : ℕ) : ConsecutiveBlockMinimizationInstance :=
  (3, [[true, true, false], [false, true, true], [true, false, true]], K)

/-- Keeping columns `0, 1` leaves the rows `11, 01, 10`, each with consecutive ones. -/
private theorem tri2_feasible : ConsecutiveOnesSubmatrixFeasible (tri 2) :=
  ⟨fun j => ⟨j, by have := j.2; change (j : ℕ) < 2 at this; change (j : ℕ) < 3; omega⟩,
    by decide, by decide⟩

/-- The decision problem accepts two columns of the pair matrix. -/
example : consecutiveOnesSubmatrixDec (bitEncode (tri 2)) = true := by
  have hw : ConsecutiveBlockMinimization.WellFormed (tri 2) := by
    unfold ConsecutiveBlockMinimization.WellFormed; decide
  simp [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, hw, tri2_feasible]

/-- In any order of all three columns the pair at the two ends has a gap. -/
private theorem tri3_infeasible : ¬ ConsecutiveOnesSubmatrixFeasible (tri 3) := by
  unfold ConsecutiveOnesSubmatrixFeasible
  decide

/-- The decision problem rejects all three columns of the pair matrix. -/
example : ConsecutiveBlockMinimization.WellFormed (tri 3) ∧
    consecutiveOnesSubmatrixDec (bitEncode (tri 3)) = false := by
  refine ⟨by unfold ConsecutiveBlockMinimization.WellFormed; decide, ?_⟩
  simp [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, tri3_infeasible]

/-- Zero columns are trivially consecutive, but the bound `0` is malformed. -/
example : ConsecutiveOnesSubmatrixFeasible (tri 0) ∧
    ¬ ConsecutiveBlockMinimization.WellFormed (tri 0) :=
  ⟨⟨fun j => j.elim0, fun a => a.elim0, fun _ _ j => j.elim0⟩,
    by unfold ConsecutiveBlockMinimization.WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : consecutiveOnesSubmatrixDec [true] = false := by
  have h : bitDecode (α := ConsecutiveBlockMinimizationInstance) [true] = none := rfl
  simp [consecutiveOnesSubmatrixDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix
