/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ConsecutiveBlockMinimizationInstance) :
    consecutiveBlockMinimizationDec (bitEncode i) = true ↔
      WellFormed i ∧ ConsecutiveBlockMinimizationFeasible i := by
  simp [consecutiveBlockMinimizationDec, bitDecode_bitEncode]

/-- The row `101` with block bound `K`. -/
private abbrev gap (K : ℕ) : ConsecutiveBlockMinimizationInstance := (3, [[true, false, true]], K)

/-- `permutedEntry` reads column `σ j` and is `false` past the last column. -/
example : permutedEntry (gap 1) (Equiv.swap 1 2) 0 1 = true ∧
    permutedEntry (gap 1) (Equiv.swap 1 2) 0 2 = false ∧
    permutedEntry (gap 1) (Equiv.refl _) 0 3 = false := by
  decide

/-- Swapping the last two columns turns `101` into `110`, a single block. -/
private theorem gap1_feasible : ConsecutiveBlockMinimizationFeasible (gap 1) :=
  ⟨Equiv.swap 1 2, by decide⟩

/-- The decision problem accepts `101` with one block once columns are reordered. -/
example : consecutiveBlockMinimizationDec (bitEncode (gap 1)) = true := by
  have hw : WellFormed (gap 1) := by unfold WellFormed; decide
  simp [consecutiveBlockMinimizationDec, bitDecode_bitEncode, hw, gap1_feasible]

/-- Without reordering `101` has two blocks: the end of a block is counted. -/
example : ((Finset.range (gap 1).2.1.length ×ˢ Finset.range (gap 1).1).filter fun p =>
    permutedEntry (gap 1) (Equiv.refl _) p.1 p.2 = true ∧
      permutedEntry (gap 1) (Equiv.refl _) p.1 (p.2 + 1) = false).card = 2 := by
  decide

/-- Two nonzero rows need two blocks, whatever the order of the single column. -/
private theorem two_rows_infeasible :
    ¬ ConsecutiveBlockMinimizationFeasible ((1, [[true], [true]], 1) :
      ConsecutiveBlockMinimizationInstance) := by
  rintro ⟨σ, h⟩
  have hσ : σ = Equiv.refl _ := Equiv.ext fun a => Subsingleton.elim _ _
  subst hσ
  exact absurd h (by decide)

/-- The decision problem rejects the well-formed two rows with bound `1`. -/
example : WellFormed ((1, [[true], [true]], 1) : ConsecutiveBlockMinimizationInstance) ∧
    consecutiveBlockMinimizationDec (bitEncode ((1, [[true], [true]], 1) :
      ConsecutiveBlockMinimizationInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [consecutiveBlockMinimizationDec, bitDecode_bitEncode, two_rows_infeasible]

/-- A short row reads its missing entries as `false`, so it is feasible, but malformed. -/
example : ConsecutiveBlockMinimizationFeasible ((2, [[true]], 1) :
      ConsecutiveBlockMinimizationInstance) ∧
    ¬ WellFormed ((2, [[true]], 1) : ConsecutiveBlockMinimizationInstance) :=
  ⟨⟨Equiv.refl _, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed (gap 0) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : consecutiveBlockMinimizationDec [true] = false := by
  have h : bitDecode (α := ConsecutiveBlockMinimizationInstance) [true] = none := rfl
  simp [consecutiveBlockMinimizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
