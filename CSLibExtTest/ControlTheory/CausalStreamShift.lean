/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.CausalStreamShift

open ControlTheory

private def nextBit (s : ℕ → Bool) (n : ℕ) : Bool := s (n + 1)

-- Deleting one entry is itself a sliding-window operator of width two.
example : ∃! rule : (Fin 2 → Bool) → Bool,
    ∀ s n, nextBit s n = rule (streamWindow 1 n s) := by
  apply (streamLookahead_iff_unique_window_rule nextBit 1).mp
  exact ⟨fun _ => rfl, fun n _ _ h => h (n + 1) (Nat.le_refl _)⟩

-- Width one cannot recover the next bit from the current bit.
example : ¬ HasStreamLookahead nextBit 0 := by
  intro h
  have hbad : false = true := h 0 (fun _ => false) (fun k => k == 1) (by
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    rfl)
  exact Bool.noConfusion hbad

private def delayedBit (s : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => s n

-- A delay with a fixed startup value is causal but does not commute with deletion.
example : HasStreamLookahead delayedBit 0 ∧
    ¬ (∀ s, delayedBit (streamDrop 1 s) = streamDrop 1 (delayedBit s)) := by
  constructor
  · intro n s t h
    cases n with
    | zero => rfl
    | succ n => exact h n (Nat.le_succ n)
  · intro shift
    have hbad : false = true := congrFun (shift (fun _ => true)) 0
    exact Bool.noConfusion hbad
