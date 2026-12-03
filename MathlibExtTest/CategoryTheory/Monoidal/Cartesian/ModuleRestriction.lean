/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRestriction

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

end ModuleRestrictionTest
