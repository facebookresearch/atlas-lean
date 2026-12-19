/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.FiniteObservationQuotient

namespace ControlTheory

private def hidden : Cslib.FLTS (Bool × Bool × Bool) Unit :=
  ⟨fun x _ ↦ (!x.1, !x.2.1, x.2.2)⟩

private def middle : Cslib.FLTS (Bool × Bool) Unit := ⟨fun x _ ↦ (!x.1, !x.2)⟩

private def forgetLast (x : Bool × Bool × Bool) : Bool × Bool := (x.1, x.2.1)

-- The intermediate realization retains a flag, but its unique quotient factor does not.
example : ∃ g : (Bool × Bool) → FiniteObservationQuotient hidden Prod.fst,
    Function.Surjective g ∧ g (true, false) = g (true, true) ∧
      g (true, false) ≠ g (false, false) := by
  have onto : Function.Surjective forgetLast := by
    intro x
    exact ⟨(x.1, x.2, false), rfl⟩
  obtain ⟨g, factors, _, reads, surj, _⟩ :=
    existsUnique_finiteObservationFactor hidden middle Prod.fst Prod.fst forgetLast onto
      (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨g, surj, ?_, ?_⟩
  · change g (forgetLast (true, false, false)) = g (forgetLast (true, true, false))
    rw [factors, factors]
    apply (finiteObservationClass_eq_iff hidden Prod.fst _ _).mpr
    have same (w : List Unit) (v a b : Bool) :
        (finiteWordState hidden (v, a, false) w).1 = (finiteWordState hidden (v, b, false) w).1 := by
      induction w generalizing v a b with
      | nil => rfl
      | cons _ _ ih => exact ih (!v) (!a) (!b)
    exact fun w ↦ same w true false true
  · intro h
    have eq := (reads (true, false)).symm.trans
      ((congrArg (finiteObservationReadout hidden Prod.fst) h).trans (reads (false, false)))
    cases eq

private def noInputs : Cslib.FLTS Bool Empty := ⟨fun _ u ↦ u.elim⟩

-- The current observation still distinguishes states when no input can be supplied.
example : finiteObservationClass noInputs id false ≠ finiteObservationClass noInputs id true := by
  intro eq
  have different := (finiteObservationClass_eq_iff noInputs id _ _).mp eq []
  cases different

end ControlTheory
