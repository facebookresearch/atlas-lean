/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TimeDependentSafetyFeedback

open ControlTheory

private def constantState : Cslib.FLTS Unit Bool := ⟨fun _ _ => ()⟩
private def safe (_ : Nat) (_ : Unit) : Prop := True
private def allowed (t : Nat) (_ : Unit) (u : Bool) : Prop := u = decide (t = 0)

private theorem viable (t : Nat) : timedSafetyKernel constantState safe allowed t () :=
  (timedSafetyKernel_iff_exists_run constantState safe allowed t ()).mpr
    ⟨fun n => decide (t + n = 0), fun _ => ⟨trivial, rfl⟩⟩

-- The same map serves two distinct initial times, and must choose different inputs there.
example : ∃ action : Nat → Unit → Bool, action 0 () = true ∧ action 1 () = false := by
  obtain ⟨action, works⟩ := exists_timedSafetyFeedback constantState safe allowed false
  exact ⟨action, (works 0 () (viable 0) 0).2, (works 1 () (viable 1) 0).2⟩

example (action : Unit → Bool) : ¬ ∀ t, allowed t () (action ()) := by
  intro h
  have first : action () = true := h 0
  have second : action () = false := h 1
  exact Bool.noConfusion (first.symm.trans second)

-- The state is always safe, but permissions close at time one, so no infinite run exists.
example : ¬ timedSafetyKernel constantState safe (fun t _ _ => t < 1) 0 () := by
  intro h
  obtain ⟨_, _, _, next⟩ := (timedSafetyKernel_iff_step constantState safe _ 0 ()).mp h
  obtain ⟨_, _, allowedNext, _⟩ := (timedSafetyKernel_iff_step constantState safe _ 1 ()).mp next
  exact Nat.lt_irrefl 1 allowedNext
