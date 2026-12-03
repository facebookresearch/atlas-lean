/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierGrouping
public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarMonoidalCoefficients

/-!
# Both original endpoint faces in every bimodule-bar degree

The original first-factor right action is carried through the actual
free-right power naturality. The original last-factor left action is
carried through the actual coefficient naturality. These prove both full
endpoint-face squares for the genuine original monoidal-bar functor.
No endpoint comparison, symmetry, unit cofibrancy or model outcome is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Bimod.BareBarCarrierEndpointFaces

open CategoryTheory MonoidalCategory Opposite MonObj
open BareBarCarrierGrouping
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A B D : Mon C)

/-- The complete native right-action power retains the original outer
tensor associator and last-factor left action after the actual power cast. -/
theorem rightActionPow_hom (M : Bimod B D) (n : ℕ) (Y : Mod C A.X) :
    (Monad.rightActionPow (BareBarModules.monad A B)
      (BareBarModules.rightModule A B D M) n Y).hom =
      ((successorCarrierIso A B n Y).hom ▷ M.X) ≫
        (α_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X B.X M.X).hom ≫
          ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ◁ M.actLeft := by
  have h := Monad.rightActionPow_eq (BareBarModules.monad A B)
    (BareBarModules.rightModule A B D M) n Y
  have hc := congrArg
    (fun (k : (BareBarModules.targetFunctor A B D M).obj
      ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y) ⟶
        (BareBarModules.targetFunctor A B D M).obj
          ((Monad.monadPow (BareBarModules.monad A B) n).obj Y)) => k.hom) h
  change (Monad.rightActionPow (BareBarModules.monad A B)
      (BareBarModules.rightModule A B D M) n Y).hom =
    ((eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom
      ⊗ₘ (𝟙 M.X)) ≫
        ((α_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X B.X M.X).hom ≫
          (𝟙 ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ⊗ₘ M.actLeft)) at hc
  change (Monad.rightActionPow (BareBarModules.monad A B)
      (BareBarModules.rightModule A B D M) n Y).hom =
    ((eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom ▷ M.X) ≫
      (α_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X B.X M.X).hom ≫
        ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ◁ M.actLeft
  simpa only [tensorHom_id, id_tensorHom] using hc

/-- Every original first-factor action agrees with the actual monoidal
right-action power under the full carrier grouping. -/
@[reassoc]
theorem first_action_intertwines (N : Bimod A B) (n : ℕ) (X : C) :
    (((Monad.monadPow (BareBarModules.monad A B) n).map
        ((BareBarModules.leftModule A B).action.app N)).hom ▷ X) ≫
          (groupingIso A B n (toLeftModule N) X).hom =
      (groupingIso A B (n + 1) (toLeftModule N) X).hom ≫
        Monad.rightActionPow (Monad.tensorMonad B.X)
          (BareBarMonoidalCoefficients.rightAction A B N) n X := by
  induction n generalizing X with
  | zero =>
      change (((BareBarModules.leftModule A B).action.app N).hom ▷ X) ≫
        (groupingIso A B 0 (toLeftModule N) X).hom = _
      rw [BareStrictBar.leftModule_action_hom]
      change (N.actRight ▷ X) ≫ 𝟙 _ =
        ((𝟙 (N.X ⊗ B.X) ▷ X) ≫ (α_ N.X B.X X).hom ≫ 𝟙 _) ≫
          ((α_ N.X B.X X).inv ≫ (N.actRight ▷ X))
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id,
        Iso.hom_inv_id_assoc]
  | succ n ih =>
      let Y := toLeftModule N
      let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
      let P' := (Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y
      let c := (successorCarrierIso A B n Y).hom
      let d := (successorCarrierIso A B (n + 1) Y).hom
      let a := (BareBarModules.leftModule A B).action.app N
      let q : P'.X ⟶ P.X := ((Monad.monadPow (BareBarModules.monad A B) n).map a).hom
      let q' : ((Monad.monadPow (BareBarModules.monad A B) (n + 2)).obj Y).X ⟶ P'.X :=
        ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).map a).hom
      have h : q' ≫ c = d ≫ (q ▷ B.X) := by
        have he := Monad.monadPow_succ_obj_eq_naturality (BareBarModules.monad A B) n a
        have hc := congrArg
          (fun (k : (Monad.monadPow (BareBarModules.monad A B) (n + 2)).obj Y ⟶
            (BareBarModules.monad A B).obj
              ((Monad.monadPow (BareBarModules.monad A B) n).obj Y)) => k.hom) he
        change ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).map a).hom ≫
            (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom =
          (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) (n + 1) Y)).hom ≫
            (((Monad.monadPow (BareBarModules.monad A B) n).map a).hom ▷ B.X)
        simpa only [Mod.comp_hom', rightFreeMonad_map_hom] using hc
      change (q' ▷ X) ≫ ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom) =
        ((d ▷ X) ≫ (α_ P'.X B.X X).hom ≫
          (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom) ≫
            Monad.rightActionPow (Monad.tensorMonad B.X)
              (BareBarMonoidalCoefficients.rightAction A B N) n (B.X ⊗ X)
      calc
        (q' ▷ X) ≫ ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
            (groupingIso A B n Y (B.X ⊗ X)).hom) =
          (d ▷ X) ≫ ((q ▷ B.X) ▷ X) ≫ (α_ P.X B.X X).hom ≫
            (groupingIso A B n Y (B.X ⊗ X)).hom := by
              simpa only [comp_whiskerRight, Category.assoc] using congrArg
                (fun k => (k ▷ X) ≫ (α_ P.X B.X X).hom ≫
                  (groupingIso A B n Y (B.X ⊗ X)).hom) h
        _ = (d ▷ X) ≫ (α_ P'.X B.X X).hom ≫ (q ▷ (B.X ⊗ X)) ≫
            (groupingIso A B n Y (B.X ⊗ X)).hom := by
              simpa only [Category.assoc] using congrArg
                (fun k => (d ▷ X) ≫ k ≫ (groupingIso A B n Y (B.X ⊗ X)).hom)
                  (associator_naturality_left q B.X X)
        _ = _ := by
          simpa only [Category.assoc] using congrArg
            (fun k => (d ▷ X) ≫ (α_ P'.X B.X X).hom ≫ k) (ih (B.X ⊗ X))

/-- The genuine first public face square in every degree retains the
original first bimodule action and the actual monoidal-bar face. -/
@[reassoc]
theorem first_face_intertwines (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    ((BareStrictBar.bar A B D N M).δ (0 : Fin (n + 2))).hom ≫
        (degreeIso A B D N M n).hom =
      (degreeIso A B D N M (n + 1)).hom ≫
        (BareBarMonoidalCoefficients.bar A B D N M).δ (0 : Fin (n + 2)) := by
  rw [BareStrictBar.bar_face, Monad.barFaceApp_of_val_last (by simp)]
  change ((BareBarModules.targetFunctor A B D M).map
      ((Monad.monadPow (BareBarModules.monad A B) n).map
        ((BareBarModules.leftModule A B).action.app N))).hom ≫
      (groupingIso A B n (toLeftModule N) M.X).hom =
    (groupingIso A B (n + 1) (toLeftModule N) M.X).hom ≫
      (BareBarMonoidalCoefficients.bar A B D N M).δ (0 : Fin (n + 2))
  rw [BareBarModules.targetFunctor_map_hom, BareBarMonoidalCoefficients.first_face]
  exact first_action_intertwines A B N n M.X

/-- The genuine last public face square in every degree retains the
original last bimodule action and actual monoidal-bar face. -/
@[reassoc]
theorem last_face_intertwines (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    ((BareStrictBar.bar A B D N M).δ (Fin.last (n + 1))).hom ≫
        (degreeIso A B D N M n).hom =
      (degreeIso A B D N M (n + 1)).hom ≫
        (BareBarMonoidalCoefficients.bar A B D N M).δ (Fin.last (n + 1)) := by
  rw [BareStrictBar.bar_face, Monad.barFaceApp_of_val_zero (by simp),
    rightActionPow_hom, BareBarMonoidalCoefficients.last_face]
  let Y := toLeftModule N
  let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
  let c := (successorCarrierIso A B n Y).hom
  change ((c ▷ M.X) ≫ (α_ P.X B.X M.X).hom ≫ P.X ◁ M.actLeft) ≫
      (groupingIso A B n Y M.X).hom =
    ((c ▷ M.X) ≫ (α_ P.X B.X M.X).hom ≫
      (groupingIso A B n Y (B.X ⊗ M.X)).hom) ≫
        (N.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map M.actLeft)
  have ht := groupingIso_naturality_right A B n Y M.actLeft
  change (P.X ◁ M.actLeft) ≫ (groupingIso A B n Y M.X).hom =
    (groupingIso A B n Y (B.X ⊗ M.X)).hom ≫
      (N.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map M.actLeft) at ht
  simpa only [Category.assoc] using congrArg
    (fun k => (c ▷ M.X) ≫ (α_ P.X B.X M.X).hom ≫ k)
      ht

end Bimod.BareBarCarrierEndpointFaces
