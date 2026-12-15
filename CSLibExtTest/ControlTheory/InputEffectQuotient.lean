/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.InputEffectQuotient

open ControlTheory

private def readFirst : Cslib.FLTS Bool (Bool × Bool) := ⟨fun _ u => u.1⟩

-- The second input coordinate is redundant, so these different inputs share one label.
example : inputEffectClass readFirst (true, false) = inputEffectClass readFirst (true, true) :=
  (inputEffectClass_eq_iff readFirst _ _).mpr fun _ => rfl

-- The quotient still distinguishes inputs that produce different next states.
example : inputEffectClass readFirst (true, false) ≠ inputEffectClass readFirst (false, false) :=
  fun equal => Bool.noConfusion ((inputEffectClass_eq_iff readFirst _ _).mp equal false)

example (x : Bool) (input : Nat → Bool × Bool) :
    trajectory (quotientInputs readFirst) x (fun n => inputEffectClass readFirst (input n)) =
      trajectory readFirst x input := trajectory_quotientInputs readFirst x input

-- Even when only the classes are given, there is an original stream producing the same run.
example (labels : Nat → Quotient (inputEffectSetoid readFirst)) :
    ∃ input, trajectory readFirst false input = trajectory (quotientInputs readFirst) false labels :=
  (exists_trajectory_quotientInputs_iff readFirst false _).mp ⟨labels, rfl⟩
