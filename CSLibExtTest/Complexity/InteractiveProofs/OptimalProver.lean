/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.OptimalProver

/-! Tests for `Cslib.Complexity.InteractiveProofs`: the bounded-length bitstring enumeration, the
list fold `optValList` on a one-round coin-guessing game, and the main bounds applied to that
game (no prover guesses one hidden coin on both coin strings, and some prover guesses it on
one). -/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofsTests

open Cslib.Complexity.Classes Cslib.Complexity.InteractiveProofs

/-- Computation: the bitstrings of length at most one. -/
example : bitsList 1 = [[], [false], [true]] := rfl

/-- Membership in `bitsLE` is the length bound. -/
example : [true, false] ∈ bitsLE 2 ∧ [true, false, true] ∉ bitsLE 2 := by
  simp [mem_bitsLE]

/-- The verifier of the guessing game sends the empty message. -/
def guessMsg : List Bool × List Bool × List (List Bool) → List Bool := fun _ => []

/-- The verifier of the guessing game accepts when the transcript is `[[], coins]`, that is,
when the prover's reply equals the coin string. -/
def guessDec : List Bool × List Bool × List (List Bool) → Bool :=
  fun p => decide (p.2.2 = [[], p.2.1])

/-- Computation: the coin strings of length two, in the order of `coinList`. -/
example : (coinList 2).map List.ofFn =
    [[false, false], [true, false], [false, true], [true, true]] := by
  decide

/-- Computation: the optimal prover guesses the coin on one of the two coin strings. -/
theorem guess_optValList : optValList 1 guessMsg guessDec [] [] 1 (coinList 1) = 1 := by
  decide

theorem guess_optVal :
    optVal 1 guessMsg guessDec [] [] 1 (Finset.univ : Finset (Fin 1 → Bool)) = 1 := by
  rw [optVal_univ_eq_optValList_coinList, guess_optValList]

/-- The optimal value is at most the number of coin strings. -/
example : optVal 1 guessMsg guessDec [] [] 1 (Finset.univ : Finset (Fin 1 → Bool)) ≤ 2 :=
  (optVal_le_card 1 guessMsg guessDec [] 1 [] Finset.univ).trans_eq (by simp)

/-- No prover guesses the coin on both coin strings. -/
example (P : List (List Bool) → List Bool) :
    Set.ncard {coins : Fin 1 → Bool |
      IPGame 1 guessMsg guessDec P [] (List.ofFn coins) 1 [] = true} ≤ 1 := by
  have h := ncard_le_optVal 1 guessMsg guessDec [] P 1 (s := 1)
  rwa [guess_optVal] at h

/-- Some prover guesses the coin on exactly one coin string. -/
example : ∃ P : List (List Bool) → List Bool,
    Set.ncard {coins : Fin 1 → Bool |
      IPGame 1 guessMsg guessDec P [] (List.ofFn coins) 1 [] = true} = 1 := by
  obtain ⟨P, hP⟩ := exists_ncard_eq_optVal 1 guessMsg guessDec [] 1 (s := 1)
  exact ⟨P, hP.trans guess_optVal⟩

end Cslib.Complexity.InteractiveProofsTests
