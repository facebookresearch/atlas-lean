/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRestriction
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Algebra.Ring.Prod

/-! Scalar restriction checks over arbitrary, possibly noncommutative, internal rings. -/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

universe v u

namespace ModuleRestrictionTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R S T : RingObjCat C} (f : R ⟶ S) (g : S ⟶ T)

example (M : ModuleObjCat S.X) :
    ((ModuleObjCat.restrictScalars f.hom).obj M).X = M.X := rfl

example {M N : ModuleObjCat S.X} (q : M ⟶ N) :
    ((ModuleObjCat.restrictScalars f.hom).map q).hom = q.hom := rfl

example (M : ModuleObjCat S.X) {A : C} (r : A ⟶ R.X) (x : A ⟶ M.X) :
    letI := ModuleObj.scalarRestriction f.hom M.X
    r • x = (r ≫ f.hom) • x := Mod.scalarRestriction_point_smul f.hom r x

example (M : ModuleObjCat S.X) {A B : C} (k : A ⟶ B)
    (r : B ⟶ R.X) (x : B ⟶ M.X) :
    letI := ModuleObj.scalarRestriction f.hom M.X
    k ≫ (r • x) = (k ≫ r) • (k ≫ x) := by
  let := ModuleObj.scalarRestriction f.hom M.X
  exact ModObj.comp_smul k r x

example : (ModuleObjCat.restrictScalars f.hom).Additive := inferInstance

example (M : ModuleObjCat R.X) :
    ((ModuleObjCat.restrictScalarsIdIso R.X).hom.app M).hom = 𝟙 M.X :=
  ModuleObjCat.restrictScalarsIdIso_hom_app_hom R.X M

example (M : ModuleObjCat R.X) :
    ((ModuleObjCat.restrictScalarsIdIso R.X).inv.app M).hom = 𝟙 M.X :=
  ModuleObjCat.restrictScalarsIdIso_inv_app_hom R.X M

example (M : ModuleObjCat R.X) :
    (ModuleObjCat.restrictScalarsIdIso R.X).inv.app M ≫
      (ModuleObjCat.restrictScalarsIdIso R.X).hom.app M = 𝟙 M := by
  simp

example (M : ModuleObjCat T.X) :
    ((ModuleObjCat.restrictScalarsCompIso f.hom g.hom).hom.app M).hom = 𝟙 M.X :=
  ModuleObjCat.restrictScalarsCompIso_hom_app_hom f.hom g.hom M

example (M : ModuleObjCat T.X) :
    ((ModuleObjCat.restrictScalarsCompIso f.hom g.hom).inv.app M).hom = 𝟙 M.X :=
  ModuleObjCat.restrictScalarsCompIso_inv_app_hom f.hom g.hom M

example (M : ModuleObjCat T.X) :
    (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).hom.app M ≫
      (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).inv.app M = 𝟙 _ := by
  simp

example {M N : ModuleObjCat T.X} (q : M ⟶ N) :
    (ModuleObjCat.restrictScalars (f.hom ≫ g.hom)).map q ≫
        (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).hom.app N =
      (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).hom.app M ≫
        (ModuleObjCat.restrictScalars g.hom ⋙ ModuleObjCat.restrictScalars f.hom).map q :=
  (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).hom.naturality q

example (M : ModuleObjCat T.X) :
    (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).inv.app M ≫
      (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).hom.app M = 𝟙 _ := by
  simp

example {M N : ModuleObjCat T.X} (q : M ⟶ N) :
    (ModuleObjCat.restrictScalars g.hom ⋙ ModuleObjCat.restrictScalars f.hom).map q ≫
        (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).inv.app N =
      (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).inv.app M ≫
        (ModuleObjCat.restrictScalars (f.hom ≫ g.hom)).map q :=
  (ModuleObjCat.restrictScalarsCompIso f.hom g.hom).inv.naturality q

example {M N : ModuleObjCat S.X} (p q : M ⟶ N) :
    (ModuleObjCat.restrictScalars f.hom).map (p - q) =
      (ModuleObjCat.restrictScalars f.hom).map p -
        (ModuleObjCat.restrictScalars f.hom).map q := by
  simp

example (M : ModuleObjCat S.X) :
    γ[R.X, ((ModuleObjCat.restrictScalars f.hom).obj M).X] =
      (f.hom ▷ M.X) ≫ γ[S.X, M.X] :=
  ModuleObjCat.restrictScalars_obj_smul f.hom M

section ProductRingSwap

@[instance_reducible]
private def productRingObj (S : Type) [Ring S] : RingObj (C := Type) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2

local instance : RingObj (C := Type) (Int × Int) := productRingObj (Int × Int)

private def swapRingHom : (Int × Int : Type) ⟶ Int × Int := ↾Prod.swap

private instance swapRingHom_isRingHom : IsRingHom swapRingHom where
  zero_hom := by ext p <;> rfl
  add_hom := by ext p <;> rfl
  one_hom := by ext p <;> rfl
  mul_hom := by ext p <;> rfl

example : swapRingHom ≫ swapRingHom = 𝟙 (Int × Int) := by
  ext p <;> rfl

/-- Restriction along swap exchanges the scalar components before multiplying the vector. -/
example :
    ((ModuleObjCat.restrictScalars swapRingHom).obj
      (ModuleObjCat.regular (Int × Int : Type))).moduleObj.toModObj.smul
        ((1, 0), (2, 3)) = ((0, 3) : Int × Int) := rfl

/-- The restricted action differs from the original regular action at `(1,0)`. -/
example :
    ((ModuleObjCat.restrictScalars swapRingHom).obj
      (ModuleObjCat.regular (Int × Int : Type))).moduleObj.toModObj.smul
        ((1, 0), (2, 3)) ≠
      (ModuleObjCat.regular (Int × Int : Type)).moduleObj.toModObj.smul ((1, 0), (2, 3)) := by
  change ((0, 3) : Int × Int) ≠ (2, 0)
  intro h
  have := congrArg Prod.fst h
  norm_num at this

/-- The swap followed by itself is identity; both comparison carriers retain the input. -/
example :
    (show Int × Int ⟶ Int × Int from
      ((ModuleObjCat.restrictScalarsCompIso swapRingHom swapRingHom).inv.app
        (ModuleObjCat.regular (Int × Int : Type))).hom) (2, 3) = (2, 3) := rfl

example :
    (show Int × Int ⟶ Int × Int from
      ((ModuleObjCat.restrictScalarsCompIso swapRingHom swapRingHom).hom.app
        (ModuleObjCat.regular (Int × Int : Type))).hom) (2, 3) = (2, 3) := rfl

end ProductRingSwap

end ModuleRestrictionTest
