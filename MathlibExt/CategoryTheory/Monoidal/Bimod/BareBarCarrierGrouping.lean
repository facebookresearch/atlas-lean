/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareStrictBar
public import MathlibExt.CategoryTheory.Monad.MonoidalBar

/-!
# Reassociate the actual bimodule bar carriers

The original free-right monad places the algebra factors after the first
module. The original tensor monad places the same factors before the last
module. The actual monad-power successor equation and the associators
construct the complete comparison in every degree, including zero.

Both coefficient maps vary freely. The construction uses only the
original monoidal structure and module actions. It does not assert the
face or degeneracy compatibility needed for a simplicial isomorphism,
or any cofibrancy, realization or weak-equivalence conclusion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Bimod.BareBarCarrierGrouping

open CategoryTheory Limits MonoidalCategory Opposite MonObj
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A B : Mon C)

/-- Forget the actual monad-power successor equation, retaining the complete
original free-right tensor carrier. -/
def successorCarrierIso (n : ℕ) (Y : Mod C A.X) :
    ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y).X ≅
      ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ⊗ B.X :=
  (Mod.forget (D := C) A.X).mapIso
    (eqToIso (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y))

/-- The whole successor-carrier comparison keeps the original arbitrary
source module map. -/
@[reassoc]
theorem successorCarrierIso_naturality (n : ℕ) {Y Y' : Mod C A.X} (f : Y ⟶ Y') :
    ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).map f).hom ≫
        (successorCarrierIso A B n Y').hom =
      (successorCarrierIso A B n Y).hom ≫
        (((Monad.monadPow (BareBarModules.monad A B) n).map f).hom ▷ B.X) := by
  have h := Monad.monadPow_succ_obj_eq_naturality (BareBarModules.monad A B) n f
  have hc := congrArg
    (fun (k : (Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y ⟶
      (BareBarModules.monad A B).obj
        ((Monad.monadPow (BareBarModules.monad A B) n).obj Y')) => k.hom) h
  change ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).map f).hom ≫
      (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y')).hom =
    (eqToHom (Monad.monadPow_succ_obj_eq (BareBarModules.monad A B) n Y)).hom ≫
      (((Monad.monadPow (BareBarModules.monad A B) n).map f).hom ▷ B.X)
  simpa only [Mod.comp_hom', rightFreeMonad_map_hom] using hc

/-- Move every original right-monad factor onto the last coefficient by
the original associators. Degree zero is the identity. -/
def groupingIso (A B : Mon C) : (n : ℕ) → (Y : Mod C A.X) → (X : C) →
    ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ⊗ X ≅
      Y.X ⊗ (Monad.monadPow (Monad.tensorMonad B.X) n).obj X
  | 0, _, _ => Iso.refl _
  | n + 1, Y, X =>
      (tensorRight X).mapIso (successorCarrierIso A B n Y) ≪≫
        (α_ ((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X B.X X) ≪≫
          groupingIso A B n Y (B.X ⊗ X)

/-- Reassociation retains the complete first coefficient map. -/
@[reassoc]
theorem groupingIso_naturality_left (n : ℕ) {Y Y' : Mod C A.X}
    (f : Y ⟶ Y') (X : C) :
    (((Monad.monadPow (BareBarModules.monad A B) n).map f).hom ▷ X) ≫
        (groupingIso A B n Y' X).hom =
      (groupingIso A B n Y X).hom ≫
        (f.hom ▷ (Monad.monadPow (Monad.tensorMonad B.X) n).obj X) := by
  induction n generalizing Y Y' X with
  | zero =>
      change (f.hom ▷ X) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ▷ X)
      rw [Category.comp_id, Category.id_comp]
  | succ n ih =>
      let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
      let P' := (Monad.monadPow (BareBarModules.monad A B) n).obj Y'
      let c := (successorCarrierIso A B n Y).hom
      let c' := (successorCarrierIso A B n Y').hom
      let g := ((Monad.monadPow (BareBarModules.monad A B) n).map f).hom
      let g' := ((Monad.monadPow (BareBarModules.monad A B) (n + 1)).map f).hom
      have h : g' ≫ c' = c ≫ (g ▷ B.X) :=
        successorCarrierIso_naturality A B n f
      change (g' ▷ X) ≫ ((c' ▷ X) ≫
          (α_ P'.X B.X X).hom ≫ (groupingIso A B n Y' (B.X ⊗ X)).hom) =
        ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom) ≫
            (f.hom ▷ (Monad.monadPow (Monad.tensorMonad B.X) n).obj (B.X ⊗ X))
      calc
        (g' ▷ X) ≫ ((c' ▷ X) ≫ (α_ P'.X B.X X).hom ≫
            (groupingIso A B n Y' (B.X ⊗ X)).hom) =
          (c ▷ X) ≫ ((g ▷ B.X) ▷ X) ≫ (α_ P'.X B.X X).hom ≫
            (groupingIso A B n Y' (B.X ⊗ X)).hom := by
              simpa only [comp_whiskerRight, Category.assoc] using
                congrArg (fun k => (k ▷ X) ≫ (α_ P'.X B.X X).hom ≫
                  (groupingIso A B n Y' (B.X ⊗ X)).hom) h
        _ = (c ▷ X) ≫ (α_ P.X B.X X).hom ≫ (g ▷ (B.X ⊗ X)) ≫
            (groupingIso A B n Y' (B.X ⊗ X)).hom := by
              simpa only [Category.assoc] using
                congrArg (fun k => (c ▷ X) ≫ k ≫
                  (groupingIso A B n Y' (B.X ⊗ X)).hom)
                    (associator_naturality_left g B.X X)
        _ = ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
            (groupingIso A B n Y (B.X ⊗ X)).hom) ≫
              (f.hom ▷ (Monad.monadPow (Monad.tensorMonad B.X) n).obj
                (B.X ⊗ X)) := by
              simpa only [Category.assoc] using
                congrArg (fun k => (c ▷ X) ≫ (α_ P.X B.X X).hom ≫ k)
                  (ih f (B.X ⊗ X))

/-- Reassociation retains the complete last coefficient map. -/
@[reassoc]
theorem groupingIso_naturality_right (n : ℕ) (Y : Mod C A.X)
    {X X' : C} (g : X ⟶ X') :
    (((Monad.monadPow (BareBarModules.monad A B) n).obj Y).X ◁ g) ≫
        (groupingIso A B n Y X').hom =
      (groupingIso A B n Y X).hom ≫
        (Y.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map g) := by
  induction n generalizing X X' with
  | zero =>
      change (Y.X ◁ g) ≫ 𝟙 _ = 𝟙 _ ≫ (Y.X ◁ g)
      rw [Category.comp_id, Category.id_comp]
  | succ n ih =>
      let P := (Monad.monadPow (BareBarModules.monad A B) n).obj Y
      let c := (successorCarrierIso A B n Y).hom
      change (((Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y).X ◁ g) ≫
          ((c ▷ X') ≫ (α_ P.X B.X X').hom ≫
            (groupingIso A B n Y (B.X ⊗ X')).hom) =
        ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
          (groupingIso A B n Y (B.X ⊗ X)).hom) ≫
            (Y.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map (B.X ◁ g))
      calc
        (((Monad.monadPow (BareBarModules.monad A B) (n + 1)).obj Y).X ◁ g) ≫
            ((c ▷ X') ≫ (α_ P.X B.X X').hom ≫
              (groupingIso A B n Y (B.X ⊗ X')).hom) =
          (c ▷ X) ≫ ((P.X ⊗ B.X) ◁ g) ≫ (α_ P.X B.X X').hom ≫
            (groupingIso A B n Y (B.X ⊗ X')).hom := by
              simpa only [Category.assoc] using
                congrArg (fun k => k ≫ (α_ P.X B.X X').hom ≫
                  (groupingIso A B n Y (B.X ⊗ X')).hom) (whisker_exchange c g)
        _ = (c ▷ X) ≫ (α_ P.X B.X X).hom ≫ (P.X ◁ (B.X ◁ g)) ≫
            (groupingIso A B n Y (B.X ⊗ X')).hom := by
              simpa only [Category.assoc] using
                congrArg (fun k => (c ▷ X) ≫ k ≫
                  (groupingIso A B n Y (B.X ⊗ X')).hom)
                    (associator_naturality_right P.X B.X g)
        _ = ((c ▷ X) ≫ (α_ P.X B.X X).hom ≫
            (groupingIso A B n Y (B.X ⊗ X)).hom) ≫
              (Y.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map (B.X ◁ g)) := by
              simpa only [Category.assoc] using
                congrArg (fun k => (c ▷ X) ≫ (α_ P.X B.X X).hom ≫ k)
                  (ih (B.X ◁ g))

/-- The actual comparison is natural in both arbitrary coefficient maps
at once, with the original ordered tensor of the two maps. -/
@[reassoc]
theorem groupingIso_naturality (n : ℕ) {Y Y' : Mod C A.X} (f : Y ⟶ Y')
    {X X' : C} (g : X ⟶ X') :
    (((Monad.monadPow (BareBarModules.monad A B) n).map f).hom ⊗ₘ g) ≫
        (groupingIso A B n Y' X').hom =
      (groupingIso A B n Y X).hom ≫
        (f.hom ⊗ₘ (Monad.monadPow (Monad.tensorMonad B.X) n).map g) := by
  rw [tensorHom_def, Category.assoc, groupingIso_naturality_right,
    ← Category.assoc, groupingIso_naturality_left, Category.assoc,
    ← tensorHom_def]

/-- The actual bimodule-bar degree is compared to the same original
monoidal-bar tensor word, with both endpoint actions retained upstream. -/
def degreeIso (D : Mon C) (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    ((BareStrictBar.bar A B D N M).obj (op ⦋n⦌)).X ≅
      N.X ⊗ (Monad.monadPow (Monad.tensorMonad B.X) n).obj M.X :=
  groupingIso A B n (toLeftModule N) M.X

/-- No tensor unitor or coefficient replacement is inserted in degree zero. -/
theorem degreeIso_zero (D : Mon C) (N : Bimod A B) (M : Bimod B D) :
    degreeIso A B D N M 0 = Iso.refl (N.X ⊗ M.X) := rfl

/-- The actual degree-one comparison is the original associator in the
direction from the first right action to the last left action. -/
theorem degreeIso_one_hom (D : Mon C) (N : Bimod A B) (M : Bimod B D) :
    (degreeIso A B D N M 1).hom = (α_ N.X B.X M.X).hom := by
  change (𝟙 (N.X ⊗ B.X) ▷ M.X) ≫ (α_ N.X B.X M.X).hom ≫
    𝟙 (N.X ⊗ (B.X ⊗ M.X)) = _
  rw [id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The first degree-one face keeps the original right action, with the
inverse associator required by the monoidal-bar outer action. -/
theorem degree_one_first_face (D : Mon C) (N : Bimod A B) (M : Bimod B D) :
    ((BareStrictBar.bar A B D N M).δ (0 : Fin 2)).hom ≫
        (degreeIso A B D N M 0).hom =
      (degreeIso A B D N M 1).hom ≫
        (α_ N.X B.X M.X).inv ≫ (N.actRight ▷ M.X) := by
  rw [BareStrictBar.bar_face_zero_hom, degreeIso_zero, degreeIso_one_hom, Iso.refl_hom]
  change (N.actRight ▷ M.X) ≫ 𝟙 (N.X ⊗ M.X) =
    (α_ N.X B.X M.X).hom ≫ (α_ N.X B.X M.X).inv ≫ (N.actRight ▷ M.X)
  rw [Category.comp_id, Iso.hom_inv_id_assoc]

/-- The last degree-one face keeps the original left action and the same
associator direction. -/
theorem degree_one_last_face (D : Mon C) (N : Bimod A B) (M : Bimod B D) :
    ((BareStrictBar.bar A B D N M).δ (1 : Fin 2)).hom ≫
        (degreeIso A B D N M 0).hom =
      (degreeIso A B D N M 1).hom ≫ (N.X ◁ M.actLeft) := by
  rw [BareStrictBar.bar_face_one_hom, degreeIso_zero, degreeIso_one_hom, Iso.refl_hom]
  change ((α_ N.X B.X M.X).hom ≫ N.X ◁ M.actLeft) ≫ 𝟙 (N.X ⊗ M.X) =
    (α_ N.X B.X M.X).hom ≫ N.X ◁ M.actLeft
  exact Category.comp_id _

end Bimod.BareBarCarrierGrouping
