/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BisimulationSpan

open Cslib.Modal

private def loop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩
private def loopAndDeadEnd : KripkeModel Bool Unit :=
  ⟨⟨true⟩, fun x y => x = true ∧ y = true, fun x _ => x = true⟩

private def intoLoop : BoundedMorphism loop loopAndDeadEnd where
  toFun _ := true
  atom_iff _ _ := ⟨fun _ => rfl, fun _ => trivial⟩
  forth := by intro _ _ _; exact ⟨rfl, rfl⟩
  back := by intro _ y h; exact ⟨(), trivial, h.2.symm⟩

-- The span relates the two loop points even though one leg misses a dead end.
example : Bisimulation.Bisimilar loop loopAndDeadEnd () true ∧
    ¬Function.Surjective intoLoop := by
  constructor
  · exact ⟨_, (BoundedMorphism.id loop).bisimulation_of_span intoLoop, (), rfl, rfl⟩
  · intro onto
    obtain ⟨p, hp⟩ := onto false
    exact Bool.noConfusion hp

-- The common source cannot instead send the same point to the atom-false dead end.
example : ¬ ∃ (P : Type) (Q : KripkeModel P Unit)
    (left : BoundedMorphism Q loop) (right : BoundedMorphism Q loopAndDeadEnd) (p : P),
    left p = () ∧ right p = false := by
  intro h
  obtain ⟨r, hr, hp⟩ := (bisimilar_iff_exists_bounded_span (M := loop)
    (N := loopAndDeadEnd) () false).mpr h
  exact Bool.noConfusion ((hr.atom_iff hp ()).mp trivial)
