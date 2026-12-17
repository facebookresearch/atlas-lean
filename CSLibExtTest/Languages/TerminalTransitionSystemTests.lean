/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.TerminalTransitionSystem
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Common

/-! Tests for terminal transition systems: a deterministic countdown, a loop with no terminal
configuration, and a nondeterministic branch. -/

@[expose] public section

namespace Cslib.TerminalTransitionSystemTests

/-- Counting down on the natural numbers, with `0` terminal. -/
def countdown : TerminalTransitionSystem ℕ where
  step n m := n = m + 1
  terminal := {0}
  no_step_of_terminal := by
    intro γ γ' h hs
    rw [Set.mem_singleton_iff] at h
    omega

example : countdown.step 3 2 := rfl

example : 0 ∈ countdown.terminal := rfl

example : ¬ countdown.step 0 5 := countdown.no_step_of_terminal rfl

/-- A system with no terminal configurations and a loop: the empty terminal set imposes no
constraint, and the relation may relate a configuration to itself. -/
def loop : TerminalTransitionSystem Unit where
  step _ _ := True
  terminal := ∅
  no_step_of_terminal := fun h => (h : False).elim

example : loop.step () () := trivial

/-- A nondeterministic system: `0` steps to both `1` and `2`. -/
def branch : TerminalTransitionSystem ℕ where
  step n m := n = 0 ∧ (m = 1 ∨ m = 2)
  terminal := {1, 2}
  no_step_of_terminal := by
    rintro γ γ' h ⟨rfl, -⟩
    rcases h with h | h <;> exact absurd h (by decide)

example : branch.step 0 1 ∧ branch.step 0 2 := ⟨⟨rfl, .inl rfl⟩, ⟨rfl, .inr rfl⟩⟩

end Cslib.TerminalTransitionSystemTests
