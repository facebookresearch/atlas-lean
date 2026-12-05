/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CircularBlockMinimizationDefs
import Mathlib.Data.Fintype.Perm

namespace MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ConsecutiveBlockMinimization

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConsecutiveBlockMinimizationInstance) :
    circularBlockMinimizationDec (bitEncode i) = true ↔
      WellFormed i ∧ CircularBlockMinimizationFeasible i := by
  simp [circularBlockMinimizationDec, bitDecode_bitEncode]

/-- Two columns and the rows `[1, 0]` and `[0, 1]`; bound `K`. -/
private abbrev twoRows (K : ℕ) : ConsecutiveBlockMinimizationInstance :=
  (2, [[true, false], [false, true]], K)

/-- In the given column order each row has one block of `1`'s. -/
private theorem twoRows_feasible : CircularBlockMinimizationFeasible (twoRows 2) :=
  ⟨Equiv.refl _, by decide⟩

/-- Each row has a `1` and a `0`, so every column order leaves it at least one block: bound `1`
fails. -/
private theorem twoRows_infeasible : ¬ CircularBlockMinimizationFeasible (twoRows 1) := by
  unfold CircularBlockMinimizationFeasible
  decide

/-- The decision problem accepts the encoding of `twoRows 2`. -/
example : circularBlockMinimizationDec (bitEncode (twoRows 2)) = true := by
  have hw : WellFormed (twoRows 2) := by unfold WellFormed; decide
  simp [circularBlockMinimizationDec, bitDecode_bitEncode, hw, twoRows_feasible]

/-- It rejects the encoding of the well-formed instance `twoRows 1`. -/
example : WellFormed (twoRows 1) ∧ circularBlockMinimizationDec (bitEncode (twoRows 1)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [circularBlockMinimizationDec, bitDecode_bitEncode, twoRows_infeasible]⟩

/-- Blocks wrap around: the row `[1, 0, 1]` is one circular block (its `1`'s meet across the
end), though two consecutive blocks. -/
example : CircularBlockMinimizationFeasible ((3, [[true, false, true]], 1) :
      ConsecutiveBlockMinimizationInstance) ∧
    ((Finset.range 1 ×ˢ Finset.range 3).filter fun p =>
      permutedEntry ((3, [[true, false, true]], 1) : ConsecutiveBlockMinimizationInstance)
        (Equiv.refl _) p.1 p.2 = true ∧
      permutedEntry ((3, [[true, false, true]], 1) : ConsecutiveBlockMinimizationInstance)
        (Equiv.refl _) p.1 (p.2 + 1) = false).card = 2 :=
  ⟨⟨Equiv.refl _, by decide⟩, by decide⟩

/-- A row of all `1`'s has no circular block end: it contributes nothing. -/
example : CircularBlockMinimizationFeasible ((2, [[true, true]], 0) :
    ConsecutiveBlockMinimizationInstance) :=
  ⟨Equiv.refl _, by decide⟩

/-- Malformed: a row `[1]` for two columns. Entries past the row read as `0`, so the feasibility
predicate alone accepts the instance; `WellFormed` rejects it. -/
example : CircularBlockMinimizationFeasible ((2, [[true]], 1) :
      ConsecutiveBlockMinimizationInstance) ∧
    circularBlockMinimizationDec
      (bitEncode ((2, [[true]], 1) : ConsecutiveBlockMinimizationInstance)) = false := by
  have hw : ¬ WellFormed ((2, [[true]], 1) : ConsecutiveBlockMinimizationInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨Equiv.refl _, by decide⟩, by simp [circularBlockMinimizationDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed (twoRows 0) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : circularBlockMinimizationDec [true] = false := by
  have h : bitDecode (α := ConsecutiveBlockMinimizationInstance) [true] = none := rfl
  simp [circularBlockMinimizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization
