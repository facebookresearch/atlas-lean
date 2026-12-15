/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.InputDelay

namespace ControlTheory

private def copyInput : Cslib.FLTS ℕ ℕ := ⟨fun _ u ↦ u⟩
private def history (i : Fin 2) : ℕ := 10 + i.val
private def incoming (n : ℕ) : ℕ := 50 + n

-- Before the live input reaches the plant, the initial queue is consumed in order.
example : trajectory (inputDelaySystem copyInput 2) (0, history) incoming 1 =
    (10, fun i : Fin 2 ↦ if i.val = 0 then 11 else 50) := by
  rw [trajectory_inputDelaySystem]
  apply Prod.ext
  · exact trajectory_succ copyInput 0 (delayInput 2 history incoming) 0
  · funext i
    have h : i.val = 0 ∨ i.val = 1 := by have hi := i.isLt; omega
    rcases h with h | h <;> simp [delayInput, history, incoming, h]

example : (trajectory (inputDelaySystem copyInput 2) (0, history) incoming 4).1 = 51 := by
  rw [trajectory_inputDelaySystem]
  exact trajectory_succ copyInput 0 (delayInput 2 history incoming) 3

example (emptyHistory : Fin 0 → ℕ) (n : ℕ) :
    (trajectory (inputDelaySystem copyInput 0) (0, emptyHistory) incoming n).1 =
      trajectory copyInput 0 incoming n := by
  rw [trajectory_inputDelaySystem]
  have h : delayInput 0 emptyHistory incoming = incoming :=
    funext fun k ↦ delayInput_after emptyHistory incoming (Nat.zero_le k)
  rw [h]

-- Different histories distinguish the order of the two registers.
example : delayInput 2 history (delayInput 1 (fun _ ↦ 7) incoming) =
    delayInput 3 (fun i ↦ if i.val < 2 then 10 + i.val else 7) incoming := by
  rw [delayInput_serial]
  rfl

end ControlTheory
