/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoalitionalManipulationVeto

/-! # Veto manipulation NP-completeness: consumer shapes and axioms -/

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationVeto
open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
open MetaMathlibExt.BitstringEncoding
open Cslib.GameTheory.VetoPartition

/-- The instance with nonmanipulator votes of weight `1` ranking `0`, `1`, `2` last, and one
manipulator of weight `2`. -/
private abbrev tieInstance : CoalitionalManipulationInstance :=
  ([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)], [2], 0)

/-- `tieInstance` with the manipulator's weight `2` written as the false-ended payload
`[false]`, which the canonical encoder never produces. -/
private def tieAlt : List Bool :=
  delimit (bitEncode tieInstance.1) ++ (delimit (delimit [false]) ++ [])

-- Alternate encoding: a different bit string that decodes to the same instance gets the same
-- answer.
example : tieAlt ≠ bitEncode tieInstance := by decide +kernel

example : bitDecode (α := CoalitionalManipulationInstance) tieAlt = some tieInstance := by
  decide +kernel

example : coalitionalManipulationVetoDec tieAlt =
    coalitionalManipulationVetoDec (bitEncode tieInstance) := by
  have h : bitDecode (α := CoalitionalManipulationInstance) tieAlt = some tieInstance := by
    decide +kernel
  delta coalitionalManipulationVetoDec
  simp only [h, bitDecode_bitEncode]

-- Strict tie: one manipulator of weight `2` can at best tie candidate `0` with another
-- candidate, and a tie is not a win.
example : ¬ CoalitionalManipulationVetoFeasible tieInstance := by
  rw [coalitionalManipulationVetoFeasible_iff_sublist _ _ _
    (by unfold WellFormed IsRanking; decide)]
  rintro ⟨s, hs, h1, h2⟩
  rcases List.sublist_singleton.mp hs with rfl | rfl <;> simp [vetoCount] at h1 h2

-- The tying vote does exist: vetoing candidate `1` with weight `2` gives every candidate veto
-- weight `1` or more, with `0` and `2` tied at `1`.
example : vetoCount ([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)] ++ [([0, 2, 1], 2)]) 0 =
    vetoCount ([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)] ++ [([0, 2, 1], 2)]) 2 := by
  decide

-- Two manipulators of weight `2` can win.
example : CoalitionalManipulationVetoFeasible
    ([([1, 2, 0], 1), ([0, 2, 1], 1), ([0, 1, 2], 1)], [2, 2], 0) := by
  rw [coalitionalManipulationVetoFeasible_iff_sublist _ _ _
    (by unfold WellFormed IsRanking; decide)]
  exact ⟨[2], by simp, by simp [vetoCount], by simp [vetoCount]⟩

-- The strict-tie instance is a no-instance of the decision problem in both encodings.
example : coalitionalManipulationVetoDec (bitEncode tieInstance) = false := by
  delta coalitionalManipulationVetoDec
  simp only [bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, h⟩
  revert h
  rw [show CoalitionalManipulationVetoFeasible tieInstance ↔ _ from
    coalitionalManipulationVetoFeasible_iff_sublist _ _ _ (by unfold WellFormed IsRanking; decide)]
  rintro ⟨s, hs, h1, h2⟩
  rcases List.sublist_singleton.mp hs with rfl | rfl <;>
    simp [vetoCount] at h1 h2

-- With veto totals (2, 0, 4), putting the whole weight-3 sublist on the lower opponent
-- makes candidate 0 win. Putting it on the higher opponent leaves candidate 1 ahead of 0.
private abbrev unequalVotes : List (List ℕ × ℕ) := [([1, 2, 0], 2), ([0, 1, 2], 4)]

example : CoalitionalManipulationVetoFeasible (unequalVotes, [3], 0) := by
  rw [coalitionalManipulationVetoFeasible_iff_sublist _ _ _
    (by unfold WellFormed IsRanking; decide)]
  exact ⟨[3], List.Sublist.refl _, by decide, by decide⟩

example : let lower := unequalVotes ++ [([0, 2, 1], 3)]
          let higher := unequalVotes ++ [([0, 1, 2], 3)]
          (score vetoVector lower 1 < score vetoVector lower 0 ∧
           score vetoVector lower 2 < score vetoVector lower 0) ∧
           score vetoVector higher 0 < score vetoVector higher 1 := by decide +kernel

-- The two halves, in the form stated for the problem.
example : coalitionalManipulationVetoDec ∈ Cslib.Complexity.NP :=
  coalitionalManipulationVeto_mem_NP

example : Cslib.Complexity.PolyManyOneRed
    MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec coalitionalManipulationVetoDec :=
  partitionDec_polyManyOneRed_coalitionalManipulationVeto

-- The combined result yields hardness: every NP language reduces to the problem.
example (L : Cslib.Complexity.DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L coalitionalManipulationVetoDec :=
  coalitionalManipulationVeto_npComplete.2 L hL

#print axioms coalitionalManipulationVeto_mem_NP
#print axioms partitionDec_polyManyOneRed_coalitionalManipulationVeto
#print axioms coalitionalManipulationVeto_npComplete
#print axioms coalitionalManipulationVetoFeasible_iff_sublist

end
