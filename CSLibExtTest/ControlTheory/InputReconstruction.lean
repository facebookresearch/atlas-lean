/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.InputReconstruction

open ControlTheory

private def gated : Cslib.FLTS (Bool × Bool) Bool :=
  ⟨fun x u => (x.1, if x.1 then u else false)⟩

private theorem flag (enabled : Bool) (u : Nat → Bool) (n : Nat) :
    (trajectory gated (enabled, false) u n).1 = enabled := by
  induction n with
  | zero => rw [trajectory_zero]
  | succ n ih =>
    rw [trajectory_succ]
    exact ih

-- The fixed start can have injective input updates even if the whole system does not.
example : Function.Injective (trajectory gated (true, false)) := by
  apply (trajectory_input_injective_iff gated (true, false)).mpr
  intro u n a b h
  have value : (trajectory gated (true, false) u n).1 = true := flag true u n
  have values := congrArg Prod.snd h
  change (if (trajectory gated (true, false) u n).1 then a else false) =
    (if (trajectory gated (true, false) u n).1 then b else false) at values
  simpa only [ite_eq_left value] using values

example : ¬ Function.Injective (trajectory gated (false, false)) := by
  intro injective
  have collision : gated.tr (trajectory gated (false, false) (fun _ => false) 0) false =
      gated.tr (trajectory gated (false, false) (fun _ => false) 0) true := by
    rw [trajectory_zero]
    rfl
  have same := (trajectory_input_injective_iff gated (false, false)).mp injective
    (fun _ => false) 0 collision
  exact Bool.noConfusion same
