/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.JointHomomorphism

open FirstOrder

namespace JointHomomorphismTest

private abbrev FiniteStructures (L : Language) :=
  {M : CategoryTheory.Bundled.{0} L.Structure // Finite M}

-- In the empty language both structures can be collapsed to the same one-point member.
example : Language.HasJointHomomorphismProperty
    (Set.univ : Set (FiniteStructures Language.empty)) := by
  intro A _ B _
  let D : FiniteStructures Language.empty :=
    ⟨⟨Unit, Language.emptyStructure⟩, inferInstanceAs (Finite Unit)⟩
  let : Language.empty.Structure D.1 := D.1.str
  let collapse (X : FiniteStructures Language.empty) : X.1 →[Language.empty] D.1 := {
    toFun := fun _ ↦ ()
    map_fun' f _ := Empty.elim f
    map_rel' r _ _ := Empty.elim r }
  exact ⟨D, Set.mem_univ D, ⟨collapse A⟩, ⟨collapse B⟩⟩

private def labels : Language := ⟨fun _ ↦ Empty, fun _ ↦ Bool⟩

private def labelled (b : Bool) : FiniteStructures labels :=
  ⟨⟨Unit, { funMap := fun f _ ↦ Empty.elim f, RelMap := fun r _ ↦ r = b }⟩,
    inferInstanceAs (Finite Unit)⟩

-- Each member satisfies a different relation. No member of this class receives both maps.
example : ¬ Language.HasJointHomomorphismProperty ({labelled true, labelled false} :
    Set (FiniteStructures labels)) := by
  intro h
  obtain ⟨D, hD, ⟨f⟩, ⟨g⟩⟩ := h (labelled true) (by simp) (labelled false) (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  rcases hD with rfl | rfl
  · have bad := g.map_rel (n := 0) (false : Bool) (fun _ ↦ ()) rfl
    change (false : Bool) = true at bad
    cases bad
  · have bad := f.map_rel (n := 0) (true : Bool) (fun _ ↦ ()) rfl
    change (true : Bool) = false at bad
    cases bad

end JointHomomorphismTest
