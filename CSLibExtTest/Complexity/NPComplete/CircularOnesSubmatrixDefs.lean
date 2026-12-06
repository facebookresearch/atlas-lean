/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConsecutiveBlockMinimizationInstance) :
    circularOnesSubmatrixDec (bitEncode i) = true ↔
      ConsecutiveBlockMinimization.WellFormed i ∧ CircularOnesSubmatrixFeasible i := by
  simp [circularOnesSubmatrixDec, bitDecode_bitEncode]

/-- Four columns and three rows whose `1`'s are the column pairs `{0, 1}`, `{1, 2}`, `{0, 2}`. -/
private abbrev pairs (K : ℕ) : ConsecutiveBlockMinimizationInstance :=
  (4, [[true, true, false, false], [false, true, true, false], [true, false, true, false]], K)

/-- In a row of four entries with two `1`'s, the `1`'s or the `0`'s are adjacent in a column
order exactly when the order separates neither pair. The three rows of `pairs` use the three
ways of splitting four columns into two pairs, and every order of four columns splits one of
them, so no order of all four columns works. -/
private theorem pairs_four_infeasible : ¬ CircularOnesSubmatrixFeasible (pairs 4) := by
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f → ¬ ∀ row ∈
      [[true, true, false, false], [false, true, true, false], [true, false, true, false]],
      EntriesConsecutive row f true ∨ EntriesConsecutive row f false := by
    unfold EntriesConsecutive
    decide +kernel
  rintro ⟨f, hf, h⟩
  exact key f hf h

/-- Dropping column `3` leaves three columns, where every row has at most one `0`; the columns
`0, 1, 2` in this order work. -/
private theorem pairs_three_feasible : CircularOnesSubmatrixFeasible (pairs 3) := by
  refine ⟨Fin.castLE (by decide), Fin.castLE_injective _, ?_⟩
  unfold EntriesConsecutive
  decide

/-- The decision problem accepts the encoding of `pairs 3`. -/
example : circularOnesSubmatrixDec (bitEncode (pairs 3)) = true := by
  have hw : ConsecutiveBlockMinimization.WellFormed (pairs 3) := by
    unfold ConsecutiveBlockMinimization.WellFormed; decide
  simp [circularOnesSubmatrixDec, bitDecode_bitEncode, hw, pairs_three_feasible]

/-- It rejects the encoding of the well-formed instance `pairs 4`. -/
example : ConsecutiveBlockMinimization.WellFormed (pairs 4) ∧
    circularOnesSubmatrixDec (bitEncode (pairs 4)) = false :=
  ⟨by unfold ConsecutiveBlockMinimization.WellFormed; decide, by
    simp [circularOnesSubmatrixDec, bitDecode_bitEncode, pairs_four_infeasible]⟩

/-- `EntriesConsecutive` is about the chosen order: in the order `0, 2, 1` the `1`'s of
`[1, 0, 1]` are adjacent, in the order `0, 1, 2` they are not. -/
example : EntriesConsecutive [true, false, true] (![0, 2, 1] : Fin 3 → Fin 3) true ∧
    ¬ EntriesConsecutive [true, false, true] (![0, 1, 2] : Fin 3 → Fin 3) true := by
  unfold EntriesConsecutive
  decide

/-- Malformed: a row `[1]` for two columns. Entries past the row read as `0`, so the
feasibility predicate alone accepts it with one column; `WellFormed` rejects it. -/
example : CircularOnesSubmatrixFeasible ((2, [[true]], 1) : ConsecutiveBlockMinimizationInstance) ∧
    circularOnesSubmatrixDec
      (bitEncode ((2, [[true]], 1) : ConsecutiveBlockMinimizationInstance)) = false := by
  have hw : ¬ ConsecutiveBlockMinimization.WellFormed
      ((2, [[true]], 1) : ConsecutiveBlockMinimizationInstance) := by
    unfold ConsecutiveBlockMinimization.WellFormed; decide
  refine ⟨⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, ?_⟩, by
    simp [circularOnesSubmatrixDec, bitDecode_bitEncode, hw]⟩
  unfold EntriesConsecutive
  decide

/-- Malformed: the bound `0`. -/
example : ¬ ConsecutiveBlockMinimization.WellFormed (pairs 0) := by
  unfold ConsecutiveBlockMinimization.WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : circularOnesSubmatrixDec [true] = false := by
  have h : bitDecode (α := ConsecutiveBlockMinimizationInstance) [true] = none := rfl
  simp [circularOnesSubmatrixDec, h]

end MetaMathlibExt.Complexity.NPComplete.CircularOnesSubmatrix
