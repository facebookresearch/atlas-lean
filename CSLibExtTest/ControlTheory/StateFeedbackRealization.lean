/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.StateFeedbackRealization

open ControlTheory

private def ignoreInput : Cslib.FLTS Bool Bool := ⟨fun _ _ => false⟩
private def changeAtOne (n : Nat) : Bool := decide (n = 1)

private theorem alwaysFalse (n : Nat) : trajectory ignoreInput false changeAtOne n = false := by
  cases n with
  | zero => rw [trajectory_zero]
  | succ n =>
    rw [trajectory_succ]
    rfl

-- The original state trajectory is realizable even though the inputs at repeated states differ.
example : ∃ action : Bool → Bool,
    trajectory (autonomous (fun x => ignoreInput.tr x (action x))) false (fun _ => ()) =
      trajectory ignoreInput false changeAtOne := by
  apply (exists_stateFeedback_trajectory_iff ignoreInput false changeAtOne).mpr
  intro i j _
  exact (alwaysFalse (i + 1)).trans (alwaysFalse (j + 1)).symm

example : ¬ ∃ action : Bool → Bool,
    ∀ n, action (trajectory ignoreInput false changeAtOne n) = changeAtOne n := by
  intro replay
  have equal := (exists_stateFeedback_replays_iff ignoreInput false changeAtOne).mp replay
    0 1 ((alwaysFalse 0).trans (alwaysFalse 1).symm)
  exact Bool.noConfusion equal

private def copyInput : Cslib.FLTS Bool Bool := ⟨fun _ u => u⟩

-- Starting at false, the first two states coincide but their successors differ.
example : ¬ ∃ action : Bool → Bool,
    trajectory (autonomous (fun x => copyInput.tr x (action x))) false (fun _ => ()) =
      trajectory copyInput false changeAtOne := by
  intro realization
  have first : trajectory copyInput false changeAtOne (0 + 1) = false := by
    rw [trajectory_succ]
    rfl
  have second : trajectory copyInput false changeAtOne (1 + 1) = true := by
    rw [trajectory_succ]
    rfl
  have same := (trajectory_zero copyInput false changeAtOne).trans first.symm
  have equal := (exists_stateFeedback_trajectory_iff copyInput false changeAtOne).mp realization
    0 1 same
  exact Bool.noConfusion (first.symm.trans (equal.trans second))
