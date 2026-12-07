/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMLiteralContractionNaturality
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Control.ULift

/-!
For the `ULift` monad, Boolean negation commutes with removing a wrapper and hence defines
an algebra morphism. On the free bar it flips the underlying Boolean and preserves all
wrappers; the chosen lifted extra degeneracy inserts one more wrapper.
-/

noncomputable section

open CategoryTheory Monad Opposite SimplicialObject.Augmented

namespace BarEMLiteralContractionNaturalityTest

private abbrev W := ofTypeMonad ULift.{0, 0}
private def wrapped : W.Algebra where
  A := Bool
  a := ↾fun x : ULift.{0} Bool ↦ x.down
  unit := by ext x; rfl
  assoc := by ext x; rfl

private instance : IsIso wrapped.a where
  out := ⟨↾fun x : Bool ↦ ULift.up x, by ext x; rfl, by ext x; rfl⟩

private def flip : wrapped ⟶ wrapped where
  f := ↾Bool.not
  h := by ext x; rfl

private abbrev X := emEvaluatedAugmented wrapped
private abbrev extra := emExtraAlgebra wrapped
private abbrev barFlip : X ⟶ X := (whiskeringObj _ _ emEvalAlgebra).map (emHom flip)
private abbrev d (n : ℕ) := op (SimplexCategory.mk n)

private theorem barFlip_carrier (n : ℕ) : (barFlip.left.app (d n)).f =
    W.map ((monadPow W n).map flip.f) := by
  change (((emHom flip).left.app (d n)).app ⟨PUnit.unit⟩).f = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk, algebraLeftModuleHom_f_app]
  exact Category.comp_id _

private abbrev Wrap := ULift.{0} Bool
private abbrev Wrap2 := ULift.{0} Wrap
private abbrev Wrap3 := ULift.{0} Wrap2

private theorem face1 : (X.left.δ (0 : Fin 3)).f = (↾fun x : Wrap3 ↦ x.down) := by
  change (emEvalAlgebra.map ((emBar wrapped).map (SimplexCategory.δ (0 : Fin 3)).op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := W) (R := emRightModule) (L := algebraLeftModule wrapped) 1
    (0 : Fin 3) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_zero (by rfl)]
  rfl

private theorem extra1 (x : Wrap2) : (extra.s 1).f x = (ULift.up x : Wrap3) := by
  apply ULift.down_injective
  have h := congrArg (fun k ↦ k.f x) (extra.s_comp_δ₀ 1)
  change (X.left.δ (0 : Fin 3)).f ((extra.s 1).f x) = x at h
  exact (congrArg (fun k : Wrap3 ⟶ Wrap2 ↦ k ((extra.s 1).f x)) face1).symm.trans h

private theorem flip1 (x : Wrap2) : (barFlip.left.app (d 1)).f x =
    ULift.up (ULift.up (!x.down.down)) :=
  (congrArg (fun k : Wrap2 ⟶ Wrap2 ↦ k x) (barFlip_carrier 1)).trans rfl

private theorem flip2 (x : Wrap3) : (barFlip.left.app (d 2)).f x =
    ULift.up (ULift.up (ULift.up (!x.down.down.down))) :=
  (congrArg (fun k : Wrap3 ⟶ Wrap3 ↦ k x) (barFlip_carrier 2)).trans rfl

-- Lift first, then flip the Boolean inside the three wrappers.
example : ((extra.s 1 ≫ barFlip.left.app (d 2)).f (ULift.up (ULift.up true))) =
    ULift.up (ULift.up (ULift.up false)) := by
  change (barFlip.left.app (d 2)).f ((extra.s 1).f (ULift.up (ULift.up true))) = _
  exact (congrArg (fun v : Wrap3 ↦ (barFlip.left.app (d 2)).f v) (extra1 _)).trans (flip2 _)

-- Flip inside the two wrappers first, then apply the actual lifted degree map.
example : ((barFlip.left.app (d 1) ≫ extra.s 1).f (ULift.up (ULift.up true))) =
    ULift.up (ULift.up (ULift.up false)) := by
  change (extra.s 1).f ((barFlip.left.app (d 1)).f (ULift.up (ULift.up true))) = _
  exact (congrArg (fun v : Wrap2 ↦ (extra.s 1).f v) (flip1 _)).trans (extra1 _)

private theorem augmentation : (emAugmentationAtZero wrapped).f =
    (↾fun x : Wrap ↦ x.down) := by
  have h := emLiteralAugmented_hom_zero wrapped
  unfold emLiteralAugmented at h
  rw [whiskeringObj_obj_hom_app_mk] at h
  exact h

private theorem sectionValue (b : Bool) : extra.s'.f b = (ULift.up b : Wrap) := by
  apply ULift.down_injective
  have h := congrArg (fun k ↦ k.f b) extra.s'_comp_ε
  change (emAugmentationAtZero wrapped).f (extra.s'.f b) = b at h
  exact (congrArg (fun k : Wrap ⟶ Bool ↦ k (extra.s'.f b)) augmentation).symm.trans h

example : barFlip.right.f true = false := rfl

example : (extra.s' ≫ barFlip.left.app (d 0)).f true = ULift.up false := by
  change (barFlip.left.app (d 0)).f (extra.s'.f true) = _
  exact (congrArg (fun v : Wrap ↦ (barFlip.left.app (d 0)).f v) (sectionValue true)).trans
    ((congrArg (fun k : Wrap ⟶ Wrap ↦ k (ULift.up true)) (barFlip_carrier 0)).trans rfl)

example : (barFlip.right ≫ extra.s').f true = ULift.up false := sectionValue false

example : extra.s 1 ≫ barFlip.left.app (d 2) = barFlip.left.app (d 1) ≫ extra.s 1 :=
  emExtraAlgebra_naturality flip 1

example : extra.s' ≫ barFlip.left.app (d 0) = barFlip.right ≫ extra.s' :=
  emExtraAlgebra_section_naturality flip

end BarEMLiteralContractionNaturalityTest
