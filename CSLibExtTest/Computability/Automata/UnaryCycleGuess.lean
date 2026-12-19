/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.UnaryCycleGuess

/-! # Silent choice, residues and shared multiples -/

namespace CSLibExtTest.UnaryCycleGuessTests

open UnaryCycleGuess

-- The empty input may remain at the fresh vertex, but this is not itself a final state.
example : none ∈ (machine 1 2).eval [] ∧ none ∉ (machine 1 2).accept := by
  constructor
  · rw [eval_iff]; exact Or.inl ⟨rfl,rfl⟩
  · simp [machine]

-- After six letters the start has disappeared. Both distinct tagged zero states are reachable.
example : let S := (machine 1 2).eval (List.replicate 6 ())
    none ∉ S ∧ some (.inl 0) ∈ S ∧ some (.inr 0) ∈ S := by
  dsimp only
  simp only [eval_iff, List.length_replicate]
  decide

-- A witness in exactly one branch for each divisor, followed by a miss in both branches.
example : List.replicate 4 () ∈ (machine 1 2).accepts ∧
    List.replicate 9 () ∈ (machine 1 2).accepts ∧ List.replicate 5 () ∉ (machine 1 2).accepts := by
  simp only [accepts_iff, List.length_replicate]
  decide

-- A one-state branch wraps back on every letter.
example (w : List Unit) : w ∈ (machine 0 3).accepts := (accepts_iff _ _ _).mpr (Or.inl (one_dvd _))

end CSLibExtTest.UnaryCycleGuessTests
