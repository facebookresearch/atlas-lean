/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierGrouping
public import MathlibExt.CategoryTheory.Monad.BarOuterPowerMaps

/-!
# Every original bimodule-bar interior face

The original associator pentagon carries free-right multiplication to the
original tensor-monad multiplication. Together with the complete outer
power equations this proves every raw multiplication square. The original
simplex reversal then gives every public interior face, with its full index.
No symmetry, unit cofibrancy, model or face-comparison outcome is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Bimod.BareBarCarrierMultiplications

open CategoryTheory MonoidalCategory Opposite MonObj
open BareBarCarrierGrouping
open Monad.BarOuterPowerMaps
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The original associator pentagon identifies the complete right-tensor
multiplication with the original left-tensor monad multiplication. -/
theorem rightMultiplication_tensor (M : C) [MonObj M] (P X : C) :
    (((α_ P M M).hom ≫ P ◁ μ[M]) ▷ X) ≫ (α_ P M X).hom =
      (α_ (P ⊗ M) M X).hom ≫ (α_ P M (M ⊗ X)).hom ≫
        (P ◁ (Monad.tensorMonad M).μ.app X) := by
  have hp : (α_ P M M).hom ▷ X ≫ (α_ P (M ⊗ M) X).hom =
      (α_ (P ⊗ M) M X).hom ≫ (α_ P M (M ⊗ X)).hom ≫
        P ◁ (α_ M M X).inv := by
    apply (cancel_mono (P ◁ (α_ M M X).hom)).mp
    simpa only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id] using pentagon P M M X
  calc
    (((α_ P M M).hom ≫ P ◁ μ[M]) ▷ X) ≫ (α_ P M X).hom =
        ((α_ P M M).hom ▷ X ≫ (α_ P (M ⊗ M) X).hom) ≫
          P ◁ (μ[M] ▷ X) := by
      rw [comp_whiskerRight, Category.assoc, associator_naturality_middle,
        ← Category.assoc]
    _ = ((α_ (P ⊗ M) M X).hom ≫ (α_ P M (M ⊗ X)).hom ≫
        P ◁ (α_ M M X).inv) ≫ P ◁ (μ[M] ▷ X) :=
      congrArg (fun k => k ≫ P ◁ (μ[M] ▷ X)) hp
    _ = _ := by
      rw [Monad.tensorMonad_mu_app, tensorLeftTensor_inv_app]
      change ((α_ (P ⊗ M) M X).hom ≫ (α_ P M (M ⊗ X)).hom ≫
          P ◁ (α_ M M X).inv) ≫ P ◁ (μ[M] ▷ X) =
        (α_ (P ⊗ M) M X).hom ≫ (α_ P M (M ⊗ X)).hom ≫
          P ◁ ((α_ M M X).inv ≫ (μ[M] ▷ X))
      rw [whiskerLeft_comp]
      simp only [Category.assoc]

variable (A B : Mon C)

/-- The last raw multiplication retains both actual free-right power
casts and the original monoid multiplication. -/
theorem last_multiplication_hom (n : ℕ) (Y : Mod C A.X) :
    (Monad.muAtPos (BareBarModules.monad A B) (n + 1) (Fin.last n) Y).hom ≫
        (successorCarrierIso A B n Y).hom =
      (successorCarrierIso A B (n + 1) Y).hom ≫
        ((successorCarrierIso A B n Y).hom ▷ B.X) ≫
          ((α_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X B.X B.X).hom ≫
            ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ◁ μ[B.X]) := by
  have h := muAtPos_last (BareBarModules.monad A B) n Y
  have hc := congrArg
    (fun (k : (Monad.monadPow (BareBarModules.monad A B) (n + 2)).obj Y ⟶
      (BareBarModules.monad A B).obj
        ((Monad.monadPow (BareBarModules.monad A B) n).obj Y)) => k.hom) h
  change (Monad.muAtPos (BareBarModules.monad A B) (n + 1) (Fin.last n) Y).hom ≫
      (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom =
    (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) (n + 1) Y)).hom ≫
      ((eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom ▷ B.X) ≫
        ((α_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X B.X B.X).hom ≫
          ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ◁ μ[B.X])
  simpa only [Mod.comp_hom', rightFreeMonad_map_hom, rightFreeMonad_mul_hom] using hc

/-- The last right-monad multiplication becomes the first raw
tensor-monad multiplication under the full original grouping. -/
theorem last_multiplication_intertwines (n : ℕ) (Y : Mod C A.X) (X : C) :
    ((Monad.muAtPos (BareBarModules.monad A B) (n + 1) (Fin.last n) Y).hom ▷ X) ≫
        (groupingIso A B (n + 1) Y X).hom =
      (groupingIso A B (n + 2) Y X).hom ≫
        (Y.X ◁ Monad.muAtPos (Monad.tensorMonad B.X) (n + 1) (Fin.last n).rev X) := by
  let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
  let P' := (Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y
  let c := (successorCarrierIso A B n Y).hom
  let d := (successorCarrierIso A B (n + 1) Y).hom
  let q := (Monad.muAtPos (BareBarModules.monad A B) (n + 1) (Fin.last n) Y).hom
  let m := (α_ P.X B.X B.X).hom ≫ P.X ◁ μ[B.X]
  have h : q ≫ c = d ≫ (c ▷ B.X) ≫ m := last_multiplication_hom A B n Y
  have hz : Monad.muAtPos (Monad.tensorMonad B.X) (n + 1) (Fin.last n).rev X =
      (Monad.monadPow (Monad.tensorMonad B.X) n).map
        ((Monad.tensorMonad B.X).μ.app X) := by
    rw [Fin.rev_last]
    rfl
  rw [hz]
  change (q ▷ X) ≫ ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
      (groupingIso A B n Y (B.X ⊗ X)).hom) =
    ((d ▷ X) ≫ (α_ P'.X B.X X).hom ≫ (c ▷ (B.X ⊗ X)) ≫
      (α_ P.X B.X (B.X ⊗ X)).hom ≫
        (groupingIso A B n Y (B.X ⊗ (B.X ⊗ X))).hom) ≫
          (Y.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map
            ((Monad.tensorMonad B.X).μ.app X))
  calc
    (q ▷ X) ≫ ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
        (groupingIso A B n Y (B.X ⊗ X)).hom) =
      (d ▷ X) ≫ ((c ▷ B.X) ▷ X) ≫ (m ▷ X) ≫ (α_ P.X B.X X).hom ≫
        (groupingIso A B n Y (B.X ⊗ X)).hom := by
          simpa only [comp_whiskerRight, Category.assoc] using congrArg
            (fun k => (k ▷ X) ≫ (α_ P.X B.X X).hom ≫
              (groupingIso A B n Y (B.X ⊗ X)).hom) h
    _ = (d ▷ X) ≫ ((c ▷ B.X) ▷ X) ≫ (α_ (P.X ⊗ B.X) B.X X).hom ≫
        (α_ P.X B.X (B.X ⊗ X)).hom ≫ (P.X ◁ (Monad.tensorMonad B.X).μ.app X) ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun k => (d ▷ X) ≫ ((c ▷ B.X) ▷ X) ≫ k ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom)
            (rightMultiplication_tensor B.X P.X X)
    _ = (d ▷ X) ≫ (α_ P'.X B.X X).hom ≫ (c ▷ (B.X ⊗ X)) ≫
        (α_ P.X B.X (B.X ⊗ X)).hom ≫ (P.X ◁ (Monad.tensorMonad B.X).μ.app X) ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun k => (d ▷ X) ≫ k ≫ (α_ P.X B.X (B.X ⊗ X)).hom ≫
          (P.X ◁ (Monad.tensorMonad B.X).μ.app X) ≫
            (groupingIso A B n Y (B.X ⊗ X)).hom)
              (associator_naturality_left c B.X X)
    _ = _ := by
      have ht := groupingIso_naturality_right A B n Y ((Monad.tensorMonad B.X).μ.app X)
      change (P.X ◁ (Monad.tensorMonad B.X).μ.app X) ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom =
        (groupingIso A B n Y (B.X ⊗ (B.X ⊗ X))).hom ≫
          (Y.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map
            ((Monad.tensorMonad B.X).μ.app X)) at ht
      simpa only [Category.assoc] using congrArg
        (fun k => (d ▷ X) ≫ (α_ P'.X B.X X).hom ≫ (c ▷ (B.X ⊗ X)) ≫
          (α_ P.X B.X (B.X ⊗ X)).hom ≫ k)
            ht

/-- Every raw multiplication preserves the original carrier comparison
and exactly reverses its raw position. -/
@[reassoc]
theorem multiplication_intertwines (n : ℕ) (i : Fin n) (Y : Mod C A.X) (X : C) :
    ((Monad.muAtPos (BareBarModules.monad A B) n i Y).hom ▷ X) ≫
        (groupingIso A B n Y X).hom =
      (groupingIso A B (n + 1) Y X).hom ≫
        (Y.X ◁ Monad.muAtPos (Monad.tensorMonad B.X) n i.rev X) := by
  induction n generalizing Y X with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases (last_multiplication_intertwines A B n Y X) (fun j => ?_) i
      let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
      let P' := (Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y
      let c := (successorCarrierIso A B n Y).hom
      let d := (successorCarrierIso A B (n + 1) Y).hom
      let q := (Monad.muAtPos (BareBarModules.monad A B) n j Y).hom
      let q' := (Monad.muAtPos (BareBarModules.monad A B) (n + 1) j.castSucc Y).hom
      have h : q' ≫ c = d ≫ (q ▷ B.X) := by
        have he := muAtPos_outer (BareBarModules.monad A B) n j Y
        have hc := congrArg
          (fun (k : (Monad.monadPow (BareBarModules.monad A B) (n + 2)).obj Y ⟶
            (BareBarModules.monad A B).obj
              ((Monad.monadPow (BareBarModules.monad A B) n).obj Y)) => k.hom) he
        change (Monad.muAtPos (BareBarModules.monad A B) (n + 1) j.castSucc Y).hom ≫
            (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom =
          (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) (n + 1) Y)).hom ≫
            ((Monad.muAtPos (BareBarModules.monad A B) n j Y).hom ▷ B.X)
        simpa only [Mod.comp_hom', rightFreeMonad_map_hom] using hc
      have hj : Monad.muAtPos (Monad.tensorMonad B.X) (n + 1) j.castSucc.rev X =
          Monad.muAtPos (Monad.tensorMonad B.X) n j.rev (B.X ⊗ X) := by
        rw [Fin.rev_castSucc]
        rfl
      rw [hj]
      change (q' ▷ X) ≫ ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom) =
        ((d ▷ X) ≫ (α_ P'.X B.X X).hom ≫
          (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom) ≫
            (Y.X ◁ Monad.muAtPos (Monad.tensorMonad B.X) n j.rev (B.X ⊗ X))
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
            (fun k => (d ▷ X) ≫ (α_ P'.X B.X X).hom ≫ k) (ih j Y (B.X ⊗ X))

/-- Every actual public interior face agrees with the same original
tensor-monad interior face after the full simplex reversal. -/
@[reassoc]
theorem bar_interior_face_intertwines (D : Mon C) (N : Bimod A B) (M : Bimod B D)
    (n : ℕ) (i : Fin n) :
    ((BareStrictBar.bar A B D N M).δ i.succ.castSucc).hom ≫
        (degreeIso A B D N M n).hom =
      (degreeIso A B D N M (n + 1)).hom ≫
        (N.X ◁ Monad.barMuAtPos (Monad.tensorMonad B.X) n i M.X) := by
  rw [BareStrictBar.bar_face]
  have hi : (i.succ.castSucc.rev : Fin (n + 2)).val = i.rev.val + 1 := by
    rw [Fin.rev_castSucc, Fin.rev_succ]
    rfl
  rw [Monad.barFaceApp_of_middle
    (T := BareBarModules.monad A B) (R := BareBarModules.rightModule A B D M)
    (L := BareBarModules.leftModule A B) (a := N) (k := i.rev) hi]
  change ((BareBarModules.targetFunctor A B D M).map
      (Monad.barMuAtPos (BareBarModules.monad A B) n i.rev (toLeftModule N))).hom ≫
      (groupingIso A B n (toLeftModule N) M.X).hom =
    (groupingIso A B (n + 1) (toLeftModule N) M.X).hom ≫
      (N.X ◁ Monad.barMuAtPos (Monad.tensorMonad B.X) n i M.X)
  rw [BareBarModules.targetFunctor_map_hom]
  change ((Monad.barMuAtPos (BareBarModules.monad A B) n i.rev
      (toLeftModule N)).hom ▷ M.X) ≫
        (groupingIso A B n (toLeftModule N) M.X).hom =
    (groupingIso A B (n + 1) (toLeftModule N) M.X).hom ≫
      (N.X ◁ Monad.barMuAtPos (Monad.tensorMonad B.X) n i M.X)
  simp only [Monad.barMuAtPos_rev, Fin.rev_rev]
  exact multiplication_intertwines A B n i (toLeftModule N) M.X

end Bimod.BareBarCarrierMultiplications
