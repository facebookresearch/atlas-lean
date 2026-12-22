/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.EventuallyPeriodicTrajectories
import Mathlib.Data.Fintype.Option

open ControlTheory

private def transientToggle : Cslib.FLTS (Option Bool) Unit :=
  autonomous fun x => match x with
    | none => some false
    | some b => some (!b)

private def input (_ : ℕ) : Unit := ()

-- With constant input the state need not return after one step, or return to its initial state.
example : trajectory transientToggle none input 1 = some false ∧
    trajectory transientToggle none input 2 = some true ∧
    trajectory transientToggle none input 3 = some false := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [trajectory_succ, trajectory_zero, transientToggle, autonomous_tr]

-- The repeat at times 1 and 3 propagates through the whole future, not just the next update.
example (n : ℕ) :
    trajectory transientToggle none input (1 + n) = trajectory transientToggle none input (3 + n) := by
  apply trajectory_add_eq_of_state_and_input_agree transientToggle none input
  · simp only [trajectory_succ, trajectory_zero, transientToggle, autonomous_tr]
    rfl
  · intro _
    rfl

example : ∃ i d : ℕ, i < 3 ∧ 0 < d ∧ d ≤ 3 ∧
    0 < d ∧ ∀ n, trajectory transientToggle none input (i + n + d) =
      trajectory transientToggle none input (i + n) := by
  simpa only [Fintype.card_option, Fintype.card_bool, Nat.one_mul] using
    trajectory_eventually_periodic_of_periodic_input transientToggle none input 1 (by decide)
      (fun _ => rfl)
