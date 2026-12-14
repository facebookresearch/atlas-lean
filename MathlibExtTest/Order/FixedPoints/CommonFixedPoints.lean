/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.CommonFixedPoints

private def setFirst : Prop × Prop →o Prop × Prop :=
  ⟨fun p => (True, p.2), fun _ _ h => ⟨fun _ => trivial, h.2⟩⟩

private def propagate : Prop × Prop →o Prop × Prop :=
  ⟨fun p => (p.1, p.1 ∨ p.2), fun _ _ h => ⟨h.1, Or.imp h.1 h.2⟩⟩

private theorem setFirst_inflationary (p : Prop × Prop) : p ≤ setFirst p :=
  ⟨fun _ => trivial, id⟩

private theorem propagate_inflationary (p : Prop × Prop) : p ≤ propagate p :=
  ⟨id, Or.inr⟩

-- Setting the first coordinate before propagating changes the second coordinate immediately.
example : setFirst.comp propagate ≠ propagate.comp setFirst := by
  intro h
  have same : (False ∨ False) = (True ∨ False) :=
    congrArg (fun f : Prop × Prop →o Prop × Prop => (f (False, False)).2) h
  have bad : False ∨ False := Eq.mpr same (Or.inl trivial)
  exact bad.elim id id

-- Although the maps do not commute, both compositions have the same next fixed point.
example : ((setFirst.comp propagate).nextFixed (False, False)
    ((propagate_inflationary _).trans (setFirst_inflationary _)) : Prop × Prop) =
    ((propagate.comp setFirst).nextFixed (False, False)
      ((setFirst_inflationary _).trans (propagate_inflationary _)) : Prop × Prop) :=
  setFirst.nextFixed_comp_comm_of_inflationary propagate
    setFirst_inflationary propagate_inflationary (False, False)
