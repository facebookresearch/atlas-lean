/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.CausalStreamFeedback

open ControlTheory

private def delayNot (s : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => !s n

private theorem delayNot_strict : StrictlyCausal delayNot := by
  intro n s t h
  cases n with
  | zero => rfl
  | succ n =>
    change (!s n) = (!t n)
    rw [h n (Nat.lt_succ_self n)]

-- The diagonal forgets the seed and alternates after its forced initial value.
example : diagonalStream delayNot (fun _ => true) = diagonalStream delayNot (fun _ => false) :=
  delayNot_strict.fixed_unique (delayNot_strict.diagonal_fixed _) (delayNot_strict.diagonal_fixed _)

example : diagonalStream delayNot (fun _ => true) 1 = true := rfl

-- Depending on the current input, rather than just the past, can prevent a fixed stream.
example : ¬ ∃ s : ℕ → Bool, (fun n => !s n) = s := by
  rintro ⟨s, hs⟩
  have h : (!s 0) = s 0 := congrFun hs 0
  cases h0 : s 0 <;> rw [h0] at h <;> contradiction

private def flipInput : Cslib.FLTS Bool Bool := ⟨fun _ u => !u⟩

-- Feeding the state observation back into the input yields the autonomous toggle.
example : ∃! input, observations flipInput id false input = input :=
  existsUnique_observationFeedback flipInput id false

example {input : ℕ → Bool} (h : observations flipInput id false input = input) :
    trajectory flipInput false input = trajectory (autonomous Bool.not) false (fun _ => ()) :=
  trajectory_eq_closedLoop flipInput id false h
