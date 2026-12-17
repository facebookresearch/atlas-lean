/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePointwise

/-!
Consumer checks for the equivalence between internal modules over the pointwise ring of a ring
presheaf and ordinary module presheaves: operations, semilinear restrictions, the components of
both comparison functors, and the identity components of the unit and counit.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj RingObj ModObj ModuleObj

universe w v u

namespace ModulePointwiseTest

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})

attribute [local instance] RingObj.ofFunctor

example (M : PresheafOfModules.{w} R) (X : Cᵒᵖ) (r : R.obj X) (x : M.obj X) :
    γ[R ⋙ forget RingCat, ((ModuleObj.presheafToInternal R).obj M).X].app X (r, x) = r • x := rfl

example (M : PresheafOfModules.{w} R) (X : Cᵒᵖ) (x y : M.obj X) :
    σ[((ModuleObj.presheafToInternal R).obj M).X].app X (x, y) = x + y := rfl

example {M N : PresheafOfModules.{w} R} (f : M ⟶ N) (X : Cᵒᵖ) (x : M.obj X) :
    ((ModuleObj.presheafToInternal R).map f).hom.app X x = f.app X x := rfl

example (M : ModuleObjCat (R ⋙ forget RingCat)) (X : Cᵒᵖ) (r : R.obj X) (x : M.X.obj X) :
    (show M.X.obj X from (r • (show (ModuleObj.presheafOfInternal R M).obj X from x))) =
      γ[R ⋙ forget RingCat, M.X].app X (r, x) := rfl

example (M : ModuleObjCat (R ⋙ forget RingCat)) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M.X.obj X) :
    (ModuleObj.presheafOfInternal R M).map f x = M.X.map f x :=
  ModuleObj.presheafOfInternal_map_apply R M f x

example {M N : ModuleObjCat (R ⋙ forget RingCat)} (f : M ⟶ N) (X : Cᵒᵖ) (x : M.X.obj X) :
    ((ModuleObj.internalToPresheaf R).map f).app X x = f.hom.app X x := rfl

example (M : ModuleObjCat (R ⋙ forget RingCat)) (X : Cᵒᵖ) (x : M.X.obj X) :
    ((ModuleObj.pointwiseEquivalence R).unitIso.hom.app M).hom.app X x = x ∧
      ((ModuleObj.pointwiseEquivalence R).unitIso.inv.app M).hom.app X x = x := ⟨rfl, rfl⟩

example (M : PresheafOfModules.{w} R) (X : Cᵒᵖ) (x : M.obj X) :
    ((ModuleObj.pointwiseEquivalence R).counitIso.hom.app M).app X x = x ∧
      ((ModuleObj.pointwiseEquivalence R).counitIso.inv.app M).app X x = x := ⟨rfl, rfl⟩

example (M : PresheafOfModules.{w} R) :
    ((ModuleObj.presheafToInternal R).obj M).moduleObj = ModuleObj.ofPresheaf R M := rfl

/-- The component additive group and module are the evaluated internal operations. -/
example (M : ModuleObjCat (R ⋙ forget RingCat)) (X : Cᵒᵖ) (r : R.obj X) (x y : M.X.obj X) :
    letI := ModuleObj.componentAddCommGroup R M X
    letI := ModuleObj.componentModule R M X
    x + y = σ[M.X].app X (x, y) ∧ r • x = γ[R ⋙ forget RingCat, M.X].app X (r, x) := by
  let := ModuleObj.componentAddCommGroup R M X
  let := ModuleObj.componentModule R M X
  exact ⟨rfl, rfl⟩

example {M N : ModuleObjCat (R ⋙ forget RingCat)} (f : M ⟶ N) :
    (ModuleObj.internalToPresheaf R).map f = ModuleObj.presheafHomOfInternal R f := rfl

example (M : ModuleObjCat (R ⋙ forget RingCat)) (X : Cᵒᵖ) (x : M.X.obj X) :
    (ModuleObj.pointwiseInternalIso R M).hom.hom.app X x = x ∧
      (ModuleObj.pointwiseInternalIso R M).inv.hom.app X x = x := ⟨rfl, rfl⟩

example (M : PresheafOfModules.{w} R) (X : Cᵒᵖ) (x : M.obj X) :
    (ModuleObj.pointwisePresheafIso R M).hom.app X x = x ∧
      (ModuleObj.pointwisePresheafIso R M).inv.app X x = x := ⟨rfl, rfl⟩

end ModulePointwiseTest
