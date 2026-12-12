/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ReversePCP

@[expose] public section

/-!
# Tests for the reverse and the opposite direction PCP

Over the alphabet `Bool`, writing `1` for `true` and `0` for `false`:

* `oppDominoes` lists `(1, ε)` and `(0, 10)`. Taken in this order they solve the opposite direction
  problem (top `10`, bottoms placed from right to left `10 · ε`) but not the reverse problem
  (`(ε · 10)^R = 01`).
* `reverseBottoms` turns them into `revDominoes`, `(1, ε)` and `(0, 01)`, for which the same
  sequence solves the reverse problem but not the opposite direction problem.
* The single domino `(10, 01)` is a reverse solution but no classical PCP solution.
* The domino `(1, 0)` alone solves neither problem.
* Over `Unit` the reverse problem agrees with the classical one and is decidable.
-/

set_option autoImplicit false

open Cslib.Decidability Cslib.Decidability.Post

namespace CSLibExtTest.Computability.Decidability.ReversePCP

/-- The dominoes `(1, ε)` and `(0, 10)`. -/
abbrev oppDominoes : List (Domino Bool) := [([true], []), ([false], [true, false])]

/-- The dominoes `(1, ε)` and `(0, 01)`. -/
abbrev revDominoes : List (Domino Bool) := [([true], []), ([false], [false, true])]

example : IsOppositeSolution oppDominoes oppDominoes := ⟨by simp, by simp, by decide⟩

example : ¬IsReverseSolution oppDominoes oppDominoes := fun h ↦ absurd h.2.2 (by decide)

example : reverseBottoms oppDominoes = revDominoes := by decide

example : IsReverseSolution revDominoes revDominoes := ⟨by simp, by simp, by decide⟩

example : ¬IsOppositeSolution revDominoes revDominoes := fun h ↦ absurd h.2.2 (by decide)

/-- The solution of `oppDominoes` transfers to `reverseBottoms oppDominoes`, with the same top word
`10` in the filter `{10}`. -/
example : ∃ s, IsReverseSolution (reverseBottoms oppDominoes) s ∧
    top s ∈ (({[true, false]} : Set (List Bool)) : Language Bool) :=
  (exists_isOppositeSolution_iff oppDominoes _).mp
    ⟨oppDominoes, ⟨by simp, by simp, by decide⟩, rfl⟩

example : ReversePCP (reverseBottoms oppDominoes) :=
  (oppositePCP_iff_reversePCP_reverseBottoms oppDominoes).mp
    ⟨oppDominoes, ⟨by simp, by simp, by decide⟩⟩

example : OppositePCP (reverseBottoms revDominoes) :=
  (reversePCP_iff_oppositePCP_reverseBottoms revDominoes).mp
    ⟨revDominoes, ⟨by simp, by simp, by decide⟩⟩

/-- The single domino `(10, 01)`. -/
abbrev single : List (Domino Bool) := [([true, false], [false, true])]

example : IsReverseSolution single single := ⟨by simp, by simp, by decide⟩

example : ¬IsSolution single single := fun h ↦ absurd h.2.2 (by decide)

example : ¬IsOppositeSolution [([true], [false])] [([true], [false])] := fun h ↦
  absurd h.2.2 (by decide)

example : ¬IsReverseSolution [([true], [false])] [([true], [false])] := fun h ↦
  absurd h.2.2 (by decide)

/-- Over `Unit`, one domino short on top and one short on the bottom give a reverse solution. -/
example : ReversePCP ([([(), ()], [()]), ([()], [(), ()])] : List (Domino Unit)) :=
  (reversePCP_iff_pcp_of_subsingleton _).mpr ((unaryTest_iff _).mp (by decide))

/-- Over `Unit`, dominoes all longer on top give no reverse solution. -/
example : ¬ReversePCP ([([(), ()], [()]), ([()], [])] : List (Domino Unit)) := fun h ↦
  absurd ((unaryTest_iff _).mpr ((reversePCP_iff_pcp_of_subsingleton _).mp h)) (by decide)

example : TM2Decidable (ReversePCP (α := Unit)) := tm2Decidable_reversePCP_of_subsingleton

end CSLibExtTest.Computability.Decidability.ReversePCP
