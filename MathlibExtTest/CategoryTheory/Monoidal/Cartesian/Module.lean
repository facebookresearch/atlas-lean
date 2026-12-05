/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module

/-!
Consumer checks for the internal module API. The ambient category has no closedness or limit
hypotheses, the two category universes are independent, and the scalar ring need not commute.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

noncomputable section

universe v u

namespace ModuleObjTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] {M N P : ModuleObjCat R}

example (A : C) : Module (A ⟶ R) (A ⟶ M.X) := inferInstance

example {A : C} (r s : A ⟶ R) (x y : A ⟶ M.X) :
    (r + s) • (x + y) = r • x + r • y + (s • x + s • y) := by
  simp only [add_smul, smul_add]
  exact add_add_add_comm _ _ _ _

example {A B : C} (q : A ⟶ B) (r : B ⟶ R) (x : B ⟶ M.X) :
    q ≫ (r • x) = (q ≫ r) • (q ≫ x) := ModObj.comp_smul q r x

example {A B : C} (q : A ⟶ B) (x y : B ⟶ M.X) :
    q ≫ (x - y) = q ≫ x - q ≫ y := AddGrpObj.comp_sub q x y

example (f : M ⟶ N) (g : N ⟶ P) {A : C} (r : A ⟶ R) (x : A ⟶ M.X) :
    (f ≫ g).linearMap A (r • x) = r • g.linearMap A (f.linearMap A x) := by
  simp

example (f : M ⟶ N) :
    ModuleObjCat.Hom.ofPointLaws f.hom
      (fun x y ↦ AddMonObj.add_comp x y f.hom)
      (fun r x ↦ IsModHom.map_smul f.hom r x) = f := by
  apply ModuleObjCat.hom_ext
  rfl

example : (ModuleObjCat.forget R).Faithful := inferInstance

example : (ModuleObjCat.forget R).ReflectsIsomorphisms := inferInstance

example (f : M ⟶ N) [IsIso f.hom] : IsIso f := by
  let : IsIso ((ModuleObjCat.forget R).map f) := by
    change IsIso f.hom
    infer_instance
  exact isIso_of_reflects_iso f (ModuleObjCat.forget R)

example : (ModuleObjCat.regular R).X = R := rfl

example {A : C} (r s : A ⟶ R) :
    letI := ModuleObj.regular R
    r • s = r * s := ModuleObj.regular_smul_eq_mul r s

end ModuleObjTest
