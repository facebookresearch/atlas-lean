/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierGrouping
public import MathlibExt.CategoryTheory.Monad.BarOuterPowerMaps
public import MathlibExt.CategoryTheory.Monad.BarUnitWhiskering

/-!
# Every original bimodule-bar unit insertion

The complete free-right monad insertion is carried through the original
carrier grouping. A raw right-monad position becomes its reversed raw
left-monad position. After the existing simplex reversal, this is exactly
the original public bar degeneracy, in every degree and every position.

The last-position proof uses the actual free-right unit and the original
tensor-unit square; the other positions use the actual monad-power casts.
No unit cofibrancy, symmetry, model or map-comparison outcome is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Bimod.BareBarCarrierDegeneracies

open CategoryTheory MonoidalCategory Opposite MonObj
open BareBarCarrierGrouping
open Monad.BarOuterPowerMaps
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A B : Mon C)

/-- The last raw insertion is the original free-right unit on the whole
remaining first coefficient. -/
theorem last_unit_hom (n : ℕ) (Y : Mod C A.X) :
    (Monad.etaAtPos (BareBarModules.monad A B) n (Fin.last n) Y).hom ≫
        (successorCarrierIso A B n Y).hom =
      (ρ_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X).inv ≫
        ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ◁ η[B.X] := by
  have h := etaAtPos_last (BareBarModules.monad A B) n Y
  have hc := congrArg
    (fun (k : (Monad.monadPow (BareBarModules.monad A B) n).obj Y ⟶
      (BareBarModules.monad A B).obj
        ((Monad.monadPow (BareBarModules.monad A B) n).obj Y)) => k.hom) h
  change (Monad.etaAtPos (BareBarModules.monad A B) n (Fin.last n) Y).hom ≫
      (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom =
    (ρ_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X).inv ≫
      ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ◁ η[B.X]
  simpa only [Mod.comp_hom', rightFreeMonad_unit_hom] using hc

/-- The last position is carried to the first raw tensor-monad insertion,
keeping the complete original unitors and arbitrary last coefficient. -/
theorem last_insertion_intertwines (n : ℕ) (Y : Mod C A.X) (X : C) :
    ((Monad.etaAtPos (BareBarModules.monad A B) n (Fin.last n) Y).hom ▷ X) ≫
        (groupingIso A B (n + 1) Y X).hom =
      (groupingIso A B n Y X).hom ≫
        (Y.X ◁ Monad.etaAtPos (Monad.tensorMonad B.X) n (Fin.last n).rev X) := by
  let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
  let c := (successorCarrierIso A B n Y).hom
  let q := (Monad.etaAtPos (BareBarModules.monad A B) n (Fin.last n) Y).hom
  have h : q ≫ c = (ρ_ P.X).inv ≫ P.X ◁ η[B.X] := last_unit_hom A B n Y
  have hz : Monad.etaAtPos (Monad.tensorMonad B.X) n (Fin.last n).rev X =
      (Monad.monadPow (Monad.tensorMonad B.X) n).map
        ((Monad.tensorMonad B.X).η.app X) := by
    rw [Fin.rev_last]
    cases n <;> rfl
  rw [hz]
  change (q ▷ X) ≫ ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
      (groupingIso A B n Y (B.X ⊗ X)).hom) =
    (groupingIso A B n Y X).hom ≫
      (Y.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map
        ((Monad.tensorMonad B.X).η.app X))
  calc
    (q ▷ X) ≫ ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
        (groupingIso A B n Y (B.X ⊗ X)).hom) =
      (((ρ_ P.X).inv ≫ P.X ◁ η[B.X]) ▷ X) ≫ (α_ P.X B.X X).hom ≫
        (groupingIso A B n Y (B.X ⊗ X)).hom := by
          simpa only [comp_whiskerRight, Category.assoc] using
            congrArg (fun k => (k ▷ X) ≫ (α_ P.X B.X X).hom ≫
              (groupingIso A B n Y (B.X ⊗ X)).hom) h
    _ = (P.X ◁ (Monad.tensorMonad B.X).η.app X) ≫
        (groupingIso A B n Y (B.X ⊗ X)).hom := by
          simpa only [Category.assoc] using congrArg
            (fun k => k ≫ (groupingIso A B n Y (B.X ⊗ X)).hom)
              (Monad.tensorMonad_eta_whiskerRight B.X P.X X)
    _ = _ := groupingIso_naturality_right A B n Y ((Monad.tensorMonad B.X).η.app X)

/-- Every raw right-monad insertion agrees with the complete reversed
raw tensor-monad insertion under the original grouping. -/
@[reassoc]
theorem insertion_intertwines (n : ℕ) (i : Fin (n + 1)) (Y : Mod C A.X) (X : C) :
    ((Monad.etaAtPos (BareBarModules.monad A B) n i Y).hom ▷ X) ≫
        (groupingIso A B (n + 1) Y X).hom =
      (groupingIso A B n Y X).hom ≫
        (Y.X ◁ Monad.etaAtPos (Monad.tensorMonad B.X) n i.rev X) := by
  induction n generalizing Y X with
  | zero =>
      have hi : i = Fin.last 0 := Fin.eq_zero i
      subst i
      exact last_insertion_intertwines A B 0 Y X
  | succ n ih =>
      refine Fin.lastCases (last_insertion_intertwines A B (n + 1) Y X) (fun j => ?_) i
      let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
      let P' := (Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y
      let c := (successorCarrierIso A B n Y).hom
      let c' := (successorCarrierIso A B (n + 1) Y).hom
      let q := (Monad.etaAtPos (BareBarModules.monad A B) n j Y).hom
      let q' := (Monad.etaAtPos (BareBarModules.monad A B) (n + 1) j.castSucc Y).hom
      have h : q' ≫ c' = c ≫ (q ▷ B.X) := by
        have he := etaAtPos_outer (BareBarModules.monad A B) n j Y
        have hc := congrArg
          (fun (k : (Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y ⟶
            (BareBarModules.monad A B).obj
              ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y)) => k.hom) he
        change (Monad.etaAtPos (BareBarModules.monad A B) (n + 1) j.castSucc Y).hom ≫
            (eqToHom (Monad.monadPow_succ_obj_eq
              (BareBarModules.monad A B) (n + 1) Y)).hom =
          (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom ≫
            ((Monad.etaAtPos (BareBarModules.monad A B) n j Y).hom ▷ B.X)
        simpa only [Mod.comp_hom', rightFreeMonad_map_hom] using hc
      have hj : Monad.etaAtPos (Monad.tensorMonad B.X) (n + 1) j.castSucc.rev X =
          Monad.etaAtPos (Monad.tensorMonad B.X) n j.rev (B.X ⊗ X) := by
        rw [Fin.rev_castSucc]
        rfl
      rw [hj]
      change (q' ▷ X) ≫ ((c' ▷ X) ≫ (α_ P'.X B.X X).hom ≫
          (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom) =
        ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom) ≫
            (Y.X ◁ Monad.etaAtPos (Monad.tensorMonad B.X) n j.rev (B.X ⊗ X))
      calc
        (q' ▷ X) ≫ ((c' ▷ X) ≫ (α_ P'.X B.X X).hom ≫
            (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom) =
          (c ▷ X) ≫ ((q ▷ B.X) ▷ X) ≫ (α_ P'.X B.X X).hom ≫
            (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom := by
              simpa only [comp_whiskerRight, Category.assoc] using
                congrArg (fun k => (k ▷ X) ≫ (α_ P'.X B.X X).hom ≫
                  (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom) h
        _ = (c ▷ X) ≫ (α_ P.X B.X X).hom ≫ (q ▷ (B.X ⊗ X)) ≫
            (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom := by
              simpa only [Category.assoc] using congrArg
                (fun k => (c ▷ X) ≫ k ≫
                  (groupingIso A B (n + 1) Y (B.X ⊗ X)).hom)
                    (associator_naturality_left q B.X X)
        _ = _ := by
          simpa only [Category.assoc] using congrArg
            (fun k => (c ▷ X) ≫ (α_ P.X B.X X).hom ≫ k) (ih j Y (B.X ⊗ X))

/-- The full actual public degeneracy square, with the original simplex
reversal and every original position, including degree zero. -/
@[reassoc]
theorem bar_degeneracy_intertwines (D : Mon C) (N : Bimod A B) (M : Bimod B D)
    (n : ℕ) (i : Fin (n + 1)) :
    ((BareStrictBar.bar A B D N M).σ i).hom ≫ (degreeIso A B D N M (n + 1)).hom =
      (degreeIso A B D N M n).hom ≫
        (N.X ◁ Monad.barEtaAtPos (Monad.tensorMonad B.X) n i M.X) := by
  rw [BareStrictBar.bar_degeneracy, BareBarModules.targetFunctor_map_hom]
  change ((Monad.barEtaAtPos (BareBarModules.monad A B) n i.rev
      (toLeftModule N)).hom ▷ M.X) ≫
        (groupingIso A B (n + 1) (toLeftModule N) M.X).hom =
    (groupingIso A B n (toLeftModule N) M.X).hom ≫
      (N.X ◁ Monad.barEtaAtPos (Monad.tensorMonad B.X) n i M.X)
  simp only [Monad.barEtaAtPos_rev, Fin.rev_rev]
  exact insertion_intertwines A B n i (toLeftModule N) M.X

end Bimod.BareBarCarrierDegeneracies
