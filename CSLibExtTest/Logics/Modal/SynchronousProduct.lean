/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SynchronousProduct

open Cslib.Modal

private def oneEdge : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun w v => w = false ∧ v = true, fun w _ => w = true⟩

private def toggle : KripkeModel Bool Empty :=
  ⟨⟨false⟩, fun w v => v = Bool.not w, fun _ a => a.elim⟩

private theorem toggle_serial : ∀ v, ∃ v', toggle.rel v v' := fun v => ⟨Bool.not v, rfl⟩

-- Neither coordinate can stay put in this concrete synchronous transition.
example : (oneEdge.synchronousProduct toggle).rel (false, false) (true, true) :=
  ⟨⟨rfl, rfl⟩, rfl⟩

example : ¬ (oneEdge.synchronousProduct toggle).rel (false, false) (true, false) := by
  intro h
  have hRight : false = true := h.2
  exact Bool.noConfusion hRight

-- The left diamond survives at every starting world of the serial right model.
example (v : Bool) :
    (oneEdge.synchronousProduct toggle).Satisfies (false, v) (Formula.atom ()).dia :=
  (oneEdge.synchronousProduct_satisfies_iff toggle toggle_serial (false, v) _).mpr
    ((oneEdge.satisfies_dia false _).mpr ⟨true, ⟨rfl, rfl⟩, rfl⟩)

private def dead : KripkeModel Unit Empty := ⟨⟨()⟩, fun _ _ => False, fun _ a => a.elim⟩

-- A dead right coordinate can make a false box true.
example : (oneEdge.synchronousProduct dead).Satisfies (false, ()) (.box .bot) := by
  intro q h
  exact h.2

example : ¬ oneEdge.Satisfies false (.box .bot) := fun h => h true ⟨rfl, rfl⟩
