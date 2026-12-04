/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.Algebra.Category.ModuleCat.Presheaf

/-!
# Module-valued Yoneda

An internal module defines a presheaf of modules over the ring-valued Yoneda presheaf of its
scalar object. Restriction is actual precomposition of both scalars and vectors. The module-valued
Yoneda functor is fully faithful: the component at the source identity recovers the unique
internal linear arrow, and naturality determines every other component.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped AddMonObj MonObj RingObj ModuleObj

namespace CategoryTheory.ModuleObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [RingObj R]

/-- Generalized vectors `X.unop ⟶ M.X` of an internal `R`-module form a module over the value
`(yonedaRingObj R).obj X` of the ring-valued Yoneda presheaf, with the pointwise action. -/
scoped instance yonedaRingObjModule (M : ModuleObjCat R) (X : Cᵒᵖ) :
    Module ((yonedaRingObj R).obj X) (X.unop ⟶ M.X) :=
  ModuleObj.Hom.module X.unop

/-- For an internal `R`-module `M` in a braided Cartesian category, its module presheaf over
`yonedaRingObj R` has component `(X.unop ⟶ M.X)` over the ring `(X.unop ⟶ R)`. Restriction along
`f : X ⟶ Y` is `x ↦ f.unop ≫ x`, semilinear along the same precomposition on scalars. -/
def yonedaModule (M : ModuleObjCat R) : PresheafOfModules.{v} (yonedaRingObj R) where
  obj X := ModuleCat.of ((yonedaRingObj R).obj X) (X.unop ⟶ M.X)
  map {X Y} f := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((yonedaRingObj R).map f).hom).obj
        (ModuleCat.of ((yonedaRingObj R).obj Y) (Y.unop ⟶ M.X)))
    { toFun := fun x : X.unop ⟶ M.X ↦ f.unop ≫ x
      map_add' x y := AddMonObj.comp_add f.unop x y
      map_smul' r x := ModObj.comp_smul f.unop r x }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (fun x ↦ Category.id_comp x))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext (fun x ↦ Category.assoc _ _ x))

/-- For an internal `R`-module and `f : X ⟶ Y` in the opposite category, restriction of a
vector `x : X.unop ⟶ M.X` in its module presheaf is exactly `f.unop ≫ x`. -/
lemma yonedaModule_map (M : ModuleObjCat R) {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : X.unop ⟶ M.X) :
    ((yonedaModule R M).map f x : Y.unop ⟶ M.X) = f.unop ≫ x := rfl

/-- In a braided Cartesian category, the module-valued Yoneda functor sends an internal
`R`-module `M` to the module presheaf of its generalized vectors, and a linear arrow `f` to
`x ↦ x ≫ f.hom` at every parameter object. Identity and composition are preserved. -/
def yonedaModuleFunctor : ModuleObjCat R ⥤ PresheafOfModules.{v} (yonedaRingObj R) where
  obj := yonedaModule R
  map {M N} f :=
    { app X := ModuleCat.ofHom
        { toFun := fun x : X.unop ⟶ M.X ↦ x ≫ f.hom
          map_add' x y := AddMonObj.add_comp x y f.hom
          map_smul' r x := IsModHom.map_smul f.hom r x }
      naturality g := ModuleCat.hom_ext (LinearMap.ext (fun x ↦ Category.assoc _ _ _)) }
  map_id M := by ext X x; exact Category.comp_id x
  map_comp f g := by ext X x; exact (Category.assoc _ _ _).symm

/-- For a morphism `φ` between module-valued Yoneda presheaves in a braided Cartesian category,
its component values are `φ_X(x) = x ≫ φ_M(𝟙 M)`. Naturality at the vector arrow `x` supplies
this identity, with no closedness or additional limits. -/
lemma yonedaModule_identity_value {M N : ModuleObjCat R}
    (φ : (yonedaModuleFunctor R).obj M ⟶ (yonedaModuleFunctor R).obj N) {X : C} (x : X ⟶ M.X) :
    (φ.app (op X) x : X ⟶ N.X) = x ≫ (φ.app (op M.X) (𝟙 M.X) : M.X ⟶ N.X) := by
  have h := PresheafOfModules.naturality_apply φ x.op (𝟙 M.X)
  change (φ.app (op X) (x ≫ 𝟙 M.X) : X ⟶ N.X) =
    x ≫ (φ.app (op M.X) (𝟙 M.X) : M.X ⟶ N.X) at h
  simpa only [Category.comp_id] using h

/-- The module-valued Yoneda functor for an internal ring in a braided Cartesian category is
fully faithful. Its preimage of `φ` has carrier `φ.app (op M.X) (𝟙 M.X)`; component linearity
yields internal addition and scalar compatibility. Mapping that preimage recovers `φ`, and
recovering the image of an internal linear map gives the original map. -/
def yonedaModuleFunctorFullyFaithful : (yonedaModuleFunctor R).FullyFaithful where
  preimage {M N} φ := ModuleObjCat.Hom.ofPointLaws (φ.app (op M.X) (𝟙 M.X) : M.X ⟶ N.X)
    (fun {X} x y ↦ by
      rw [← yonedaModule_identity_value R φ, ← yonedaModule_identity_value R φ,
        ← yonedaModule_identity_value R φ]
      exact (φ.app (op X)).hom.map_add x y)
    (fun {X} r x ↦ by
      rw [← yonedaModule_identity_value R φ, ← yonedaModule_identity_value R φ]
      exact (φ.app (op X)).hom.map_smul r x)
  map_preimage φ := by
    ext X x
    exact (yonedaModule_identity_value R φ x).symm
  preimage_map f := ModuleObjCat.hom_ext (Category.id_comp f.hom)

/-- The underlying type-valued presheaf of the module-valued Yoneda presheaf of `M` is
represented by its original carrier `M.X`, with identity equivalence on every generalized-vector
type. This is actual `RepresentableBy` data, not an assumed existential representation. -/
def yonedaModuleRepresentableBy (M : ModuleObjCat R) :
    ((yonedaModule R M).presheaf ⋙ forget Ab).RepresentableBy M.X where
  homEquiv {X} := Equiv.refl (X ⟶ M.X)
  homEquiv_comp _ _ := rfl

end CategoryTheory.ModuleObj
