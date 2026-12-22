/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Monad.Types
import MathlibExt.CategoryTheory.Monad.AugmentedBarBaseChangeCoherence

noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Monad

namespace CategoryTheory.AugmentedBarBaseChangeTests

universe u w

private abbrev optionMonad : CategoryTheory.Monad (Type u) := ofTypeMonad Option
private abbrev source := optionMonad.{0}
private abbrev target := optionMonad.{1}
private abbrev raiseTypes : Type ⥤ Type 1 := uliftFunctor.{1}

private def optionLiftAt : uliftFunctor.{w, u} ⋙ optionMonad.{max u w}.toFunctor ≅
    optionMonad.{u}.toFunctor ⋙ uliftFunctor.{w, u} :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso
    { toFun := fun x : Option (ULift.{w} X) ↦ ULift.up (x.map ULift.down)
      invFun := fun x ↦ x.down.map ULift.up
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by obtain ⟨_ | _⟩ := x <;> rfl })
    (fun f ↦ by ext x; cases x <;> rfl)

private def changeOptionAt : StrongEMBaseChange optionMonad.{u} optionMonad.{max u w}
    uliftFunctor.{w, u} where
  comparison := optionLiftAt.hom
  comparison_isIso := inferInstanceAs (IsIso optionLiftAt.hom)
  unit_app _ := by ext x; rfl
  multiplication_app _ := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev changeOption := changeOptionAt.{0, 1}

private theorem changeOption_comparison : changeOption.comparisonIso = optionLiftAt.{0, 1} :=
  Iso.ext rfl

private def boolean : source.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD false
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev transported := changeOption.lift.obj boolean

-- The transported point is not the reflexive comparison: it changes an outer `ULift` to an
-- inner `ULift` at the value of an option.
private theorem degreeZero_some : (changeOption.resolutionDegreeIso boolean 0).hom
    (ULift.up (some true)) = some (ULift.up true) := by
  rw [StrongEMBaseChange.resolutionDegreeIso_zero_hom, changeOption_comparison]
  rfl

example : ((changeOption.resolutionAugmentedIso boolean).inv.left.app
    (op (SimplexCategory.mk 0))) (some (ULift.up true)) = ULift.up (some true) := by
  let e := changeOption.resolutionDegreeIso boolean 0
  have h := congrArg (fun f : ULift.{1} (Option Bool) ⟶ ULift.{1} (Option Bool) ↦
    f (ULift.up (some true))) e.hom_inv_id
  change e.inv (e.hom (ULift.up (some true))) = ULift.up (some true) at h
  rw [show e.hom (ULift.up (some true)) = some (ULift.up true) from degreeZero_some] at h
  rw [StrongEMBaseChange.resolutionAugmentedIso_inv_left_app_mk]
  exact h

-- The two faces in degree one really differ on `some none`.
example : (resolutionBar transported).map (SimplexCategory.δ (0 : Fin 2)).op
    (some none) = none := by
  rw [resolutionBar_map_δ_op, barFaceApp_of_val_zero (by rfl)]
  rfl

example : (resolutionBar transported).map (SimplexCategory.δ (1 : Fin 2)).op
    (some none) = some (ULift.up false) := by
  rw [resolutionBar_map_δ_op, barFaceApp_of_val_last (by rfl)]
  rfl

example : (resolutionBar transported).map (SimplexCategory.δ (1 : Fin 3)).op
    (some (some none)) = some none := by
  rw [resolutionBar_map_δ_op, barFaceApp_of_middle (k := (0 : Fin 1)) (by rfl)]
  rfl

-- At degree two, the same triple-option input distinguishes outer from inner multiplication.
example : (resolutionBar transported).map (SimplexCategory.δ (0 : Fin 3)).op
    (some none : Option (Option (Option (ULift Bool)))) = none := by
  rw [resolutionBar_map_δ_op, barFaceApp_of_val_zero (by rfl)]
  rfl

example :
    let input : ULift.{1} (Option (Option (Option Bool))) := ULift.up (some none)
    let face := (SimplexCategory.δ (1 : Fin 3)).op
    ((raiseTypes.map ((resolutionBar boolean).map face)) ≫
        (changeOption.resolutionDegreeIso boolean 1).hom) input = some none ∧
      ((changeOption.resolutionDegreeIso boolean 2).hom ≫ (resolutionBar transported).map face)
        input = some none := by
  let input : ULift.{1} (Option (Option (Option Bool))) := ULift.up (some none)
  let face := (SimplexCategory.δ (1 : Fin 3)).op
  have square := congrArg
    (fun g : ULift.{1} (Option (Option (Option Bool))) ⟶ Option (Option (ULift.{1} Bool)) ↦
      g input) (changeOption.resolutionDegreeIso_face boolean 1 (1 : Fin 3))
  have targetPath :
      ((changeOption.resolutionDegreeIso boolean 2).hom ≫ (resolutionBar transported).map face)
        input = some none := by
    change (resolutionBar transported).map face
      ((changeOption.resolutionDegreeIso boolean 2).hom input) = some none
    have value : (changeOption.resolutionDegreeIso boolean 2).hom input = some none := by
      simp only [StrongEMBaseChange.resolutionDegreeIso, changeOption_comparison]
      rfl
    rw [value, show face = (SimplexCategory.δ (1 : Fin 3)).op from rfl,
      resolutionBar_map_δ_op, barFaceApp_of_middle (k := (0 : Fin 1)) (by rfl)]
    rfl
  exact ⟨square.trans targetPath, targetPath⟩

-- The degeneracy inserts the unit inside the outer option, so both paths preserve `none`.
example :
    let input : ULift.{1} (Option Bool) := ULift.up none
    let degeneracy := (SimplexCategory.σ (0 : Fin 1)).op
    ((raiseTypes.map ((resolutionBar boolean).map degeneracy)) ≫
        (changeOption.resolutionDegreeIso boolean 1).hom) input = none ∧
      ((changeOption.resolutionDegreeIso boolean 0).hom ≫
        (resolutionBar transported).map degeneracy) input = none := by
  have square := congrArg
    (fun g : ULift.{1} (Option Bool) ⟶ Option (Option (ULift.{1} Bool)) ↦ g (ULift.up none))
    (changeOption.resolutionDegreeIso_degeneracy boolean 0 (0 : Fin 1))
  have targetPath :
      ((changeOption.resolutionDegreeIso boolean 0).hom ≫
        (resolutionBar transported).map (SimplexCategory.σ (0 : Fin 1)).op)
          (ULift.up none) = none := by
    change (resolutionBar transported).map (SimplexCategory.σ (0 : Fin 1)).op
      ((changeOption.resolutionDegreeIso boolean 0).hom (ULift.up none)) = _
    rw [StrongEMBaseChange.resolutionDegreeIso_zero_hom, changeOption_comparison,
      resolutionBar_map_σ_op]
    rfl
  exact ⟨square.trans targetPath, targetPath⟩

private def constantFalse : boolean ⟶ boolean where
  f := ↾fun _ ↦ false
  h := by ext x; cases x <;> rfl

example : constantFalse ≠ 𝟙 boolean := by
  intro equality
  have h := congrArg (fun f : boolean ⟶ boolean ↦ f.f true) equality
  cases h

example :
    let nativeBar := resolutionAugmentedFunctor (T := source)
    let sourceBar := nativeBar ⋙ SimplicialObject.Augmented.whiskeringObj Type (Type 1) raiseTypes
    let targetBar := changeOption.lift ⋙ resolutionAugmentedFunctor (T := target)
    let comparison := changeOption.resolutionAugmentedNatIso.hom.app boolean
    let degree := op (SimplexCategory.mk 0)
    let input : ULift.{1} (Option Bool) := ULift.up (some true)
    (sourceBar.map constantFalse ≫ comparison).left.app degree input = some (ULift.up false) ∧
      (comparison ≫ targetBar.map constantFalse).left.app degree input = some (ULift.up false) := by
  let e := changeOption.resolutionAugmentedNatIso.hom
  let sourceBar := resolutionAugmentedFunctor (T := source) ⋙
    SimplicialObject.Augmented.whiskeringObj Type (Type 1) raiseTypes
  let targetBar := changeOption.lift ⋙ resolutionAugmentedFunctor (T := target)
  have square := congrArg (fun g : sourceBar.obj boolean ⟶ targetBar.obj boolean ↦
    g.left.app (op (SimplexCategory.mk 0)) (ULift.up (some true))) (e.naturality constantFalse)
  have targetPath : (e.app boolean ≫
      (changeOption.lift ⋙ resolutionAugmentedFunctor (T := target)).map constantFalse).left.app
        (op (SimplexCategory.mk 0)) (ULift.up (some true)) = some (ULift.up false) := by
    change (resolutionHom (changeOption.lift.map constantFalse)).left.app
      (op (SimplexCategory.mk 0))
      ((changeOption.resolutionDegreeIso boolean 0).hom (ULift.up (some true))) = _
    rw [degreeZero_some, resolutionHom_left]
    rfl
  exact ⟨square.trans targetPath, targetPath⟩

example : (resolutionAugmented transported).hom.app (op (SimplexCategory.mk 0))
    (none : Option (ULift Bool)) = ULift.up false := by
  rw [resolutionAugmented_hom_zero]
  rfl

example (i : Fin 2) :
    raiseTypes.map ((resolutionBar boolean).map (SimplexCategory.δ i).op) ≫
        (changeOption.resolutionDegreeIso boolean 0).hom =
      (changeOption.resolutionDegreeIso boolean 1).hom ≫
        (resolutionBar transported).map (SimplexCategory.δ i).op :=
  changeOption.resolutionDegreeIso_face boolean 0 i

example : (changeOption.resolutionAugmentedNatIso.app boolean).hom.right =
    𝟙 (ULift.{1} Bool) :=
  changeOption.resolutionAugmentedIso_hom_right boolean

example : (changeOption.resolutionAugmentedNatIso.app boolean).inv.right =
    𝟙 (ULift.{1} Bool) :=
  changeOption.resolutionAugmentedIso_inv_right boolean

example : (StrongEMBaseChange.id source).resolutionAugmentedNatIso.hom ≫
    Functor.whiskerRight (StrongEMBaseChange.liftIdIso source).hom
      (resolutionAugmentedFunctor (T := source)) =
  Functor.whiskerLeft (resolutionAugmentedFunctor (T := source))
      (SimplicialObject.Augmented.whiskeringObjIdIso (C := Type)).hom ≫
    (resolutionAugmentedFunctor (T := source)).rightUnitor.hom ≫
    (resolutionAugmentedFunctor (T := source)).leftUnitor.inv :=
  StrongEMBaseChange.resolutionAugmentedNatIso_id source

private abbrev raiseFurther : Type 1 ⥤ Type 2 := uliftFunctor.{2, 1}
private abbrev changeOptionAgain := changeOptionAt.{1, 2}

example : (changeOption.comp changeOptionAgain).resolutionAugmentedNatIso.hom ≫
    Functor.whiskerRight (changeOption.liftCompIso changeOptionAgain).hom
      (resolutionAugmentedFunctor (T := optionMonad.{2})) =
  Functor.whiskerLeft (resolutionAugmentedFunctor (T := source))
      (SimplicialObject.Augmented.whiskeringObjCompIso raiseTypes raiseFurther).hom ≫
    Functor.whiskerRight changeOption.resolutionAugmentedNatIso.hom
      (SimplicialObject.Augmented.whiskeringObj (Type 1) (Type 2) raiseFurther) ≫
    Functor.whiskerLeft changeOption.lift changeOptionAgain.resolutionAugmentedNatIso.hom :=
  changeOption.resolutionAugmentedNatIso_comp changeOptionAgain

example : ((changeOption.comp changeOptionAgain).resolutionDegreeIso boolean 0).hom
    (ULift.up (ULift.up (some true))) = some (ULift.up (ULift.up true)) := by
  rw [StrongEMBaseChange.resolutionDegreeIso_zero_hom]
  let e := (changeOption.comp changeOptionAgain).comparisonIso.app Bool
  have h := congrArg (fun f : Option (ULift.{2} (ULift.{1} Bool)) ⟶ _ ↦
    f (some (ULift.up (ULift.up true)))) e.hom_inv_id
  exact h

private abbrev trivial : CategoryTheory.Monad Type := CategoryTheory.Monad.id Type
private abbrev constBool : Type ⥤ Type := (Functor.const Type).obj Bool

private def constantChange : StrongEMBaseChange trivial trivial constBool where
  comparison := constBool.rightUnitor.hom ≫ constBool.leftUnitor.inv
  comparison_isIso := inferInstanceAs
    (IsIso (constBool.rightUnitor.hom ≫ constBool.leftUnitor.inv))
  unit_app _ := by ext x; rfl
  multiplication_app _ := by ext x; rfl

private def flipCell :
    EMBaseChange.TwoCell constantChange.toEMBaseChange constantChange.toEMBaseChange where
  carrier := (Functor.const Type).map (↾Bool.not)
  compatibility_app _ := by ext x; rfl

private def trivialAlgebra : trivial.Algebra where
  A := Bool
  a := 𝟙 Bool
  unit := by ext x; rfl
  assoc := by ext x; rfl

example : (flipCell.lift.app trivialAlgebra).f true = false := rfl

example : Functor.whiskerLeft (resolutionAugmentedFunctor (T := trivial))
      ((SimplicialObject.Augmented.whiskering Type Type).map flipCell.carrier) ≫
    constantChange.resolutionAugmentedNatIso.hom =
  constantChange.resolutionAugmentedNatIso.hom ≫
    Functor.whiskerRight flipCell.lift (resolutionAugmentedFunctor (T := trivial)) :=
  StrongEMBaseChange.resolutionAugmentedNatIso_twoCell flipCell

end CategoryTheory.AugmentedBarBaseChangeTests
