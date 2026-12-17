/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.TruffetElimination

/-! # Tests for the two-step max-plus elimination counterexample -/

namespace CSLibExtTest.TheoryOfComputation.TruffetElimination

open WantedExt.MaxPlusElimination

-- Check that the first transition retains the cost of column 0 and deletes column 1.
example : (advance initial 0 1).cost 0 = 0 ∧ (advance initial 0 1).cost 1 = ⊥ ∧
    (advance initial 0 1).remaining 0 ∧ ¬ (advance initial 0 1).remaining 1 := by
  have h : column 1 = 1 := rfl
  simp [advance, substitute, initial, h]

example : advance initial 0 1 = middle ∧ advance middle 1 0 = finalState := by
  obtain ⟨_, hfirst, hsecond, _⟩ := finite_execution_not_optimal
  obtain ⟨_, _, _, _, _, _, _, _, hfirst⟩ := hfirst
  obtain ⟨_, _, _, _, _, _, _, _, hsecond⟩ := hsecond
  exact ⟨hfirst.symm, hsecond.symm⟩

example : feasible initial output ∧ feasible initial better := by
  obtain ⟨_, _, _, _, _, hout, hbetter, _⟩ := finite_execution_not_optimal
  exact ⟨hout, hbetter⟩

example : eval initial.cost output = 1 ∧ eval finalState.cost output = 1 ∧
    eval initial.cost better = 0 := by
  simp [eval, initial, finalState, output, better]

end CSLibExtTest.TheoryOfComputation.TruffetElimination
