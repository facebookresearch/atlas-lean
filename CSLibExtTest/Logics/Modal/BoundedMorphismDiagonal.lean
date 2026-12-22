/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismDiagonal

namespace Cslib.Modal.BoundedMorphism

private def toggle : KripkeModel Bool Unit := ⟨⟨false⟩, fun x y ↦ y = !x, fun _ _ ↦ False⟩

private def duplicated : KripkeModel (Bool × Bool) Unit :=
  ⟨⟨(false, false)⟩, fun x y ↦ toggle.rel x.1 y.1, fun _ _ ↦ False⟩

private def padded : KripkeModel (Option Bool) Unit :=
  ⟨⟨none⟩, fun x y ↦ ∃ b, x = some b ∧ y = some (!b), fun _ _ ↦ False⟩

private def forgetFlag : BoundedMorphism duplicated toggle where
  toFun := Prod.fst
  atom_iff _ _ := Iff.rfl
  forth := fun h ↦ h
  back := by
    intro _ b edge
    exact ⟨(b, false), edge, rfl⟩

private def flip : BoundedMorphism toggle toggle where
  toFun x := !x
  atom_iff _ _ := Iff.rfl
  forth := by
    intro x y edge
    change y = !x at edge
    change (!y) = !(!x)
    rw [edge]
  back := by
    intro x y edge
    change y = !(!x) at edge
    exact ⟨!y, by rw [edge]; cases x <;> rfl, by cases y <;> rfl⟩

private def includeToggle : BoundedMorphism toggle padded where
  toFun := some
  atom_iff _ _ := Iff.rfl
  forth := fun {x _} edge ↦ ⟨x, rfl, congrArg some edge⟩
  back := by
    rintro x _ ⟨b, h, rfl⟩
    have same := Option.some.inj h
    subst b
    exact ⟨!x, rfl, rfl⟩

-- The left edge forgets an independent bit; the right edge misses `none`.
-- The unique filler swaps the two accessible worlds, rather than fixing them.
example : ∃ d : BoundedMorphism toggle toggle, d false = true ∧ d true = false ∧
    d.comp forgetFlag = flip.comp forgetFlag ∧ includeToggle.comp d = includeToggle.comp flip := by
  have surj : Function.Surjective forgetFlag := fun b ↦ ⟨(b, false), rfl⟩
  have inj : Function.Injective includeToggle := fun _ _ equality ↦ Option.some.inj equality
  have square : includeToggle.comp (flip.comp forgetFlag) =
      (includeToggle.comp flip).comp forgetFlag := comp_assoc _ _ _
  obtain ⟨d, left, right, unique⟩ := existsUnique_boundedDiagonal forgetFlag includeToggle
    (flip.comp forgetFlag) (includeToggle.comp flip) surj inj square
  have dEq : flip = d := unique flip rfl rfl
  exact ⟨d, dEq ▸ rfl, dEq ▸ rfl, left, right⟩

end Cslib.Modal.BoundedMorphism
