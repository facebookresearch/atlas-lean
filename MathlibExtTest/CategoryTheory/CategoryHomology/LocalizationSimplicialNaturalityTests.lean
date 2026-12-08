/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.Data.ZMod.Basic
public import
  MathlibExt.CategoryTheory.CategoryHomology.LocalizationSimplicialNaturality

/-! # Tests for localized coefficient-bar simplicial naturality -/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace CategoryTheory.CategoryHomologyLocalizationSimplicialNaturalityTests

variable {C : Type u} [Category.{u} C]
  {R : Type u} [CommRing R]
  (S : Submonoid R)
  {M N P : C ⥤ ModuleCat.{u} R}

local notation "L" => ModuleCat.localizedModuleFunctor S

private noncomputable def zeroCoefficientFunctor :
    C ⥤ ModuleCat.{u} R :=
  (Functor.const C).obj (ModuleCat.of R PUnit)

#check CategoryHomology.coefficientBarLocalizationDataIso_hom_naturality
#check
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality

example (α : M ⟶ N) :
    (SimplicialObject.Data.mapFunctor L).map
          (CategoryHomology.coefficientBarDataMap α) ≫
        (CategoryHomology.coefficientBarLocalizationDataIso S N).hom =
      (CategoryHomology.coefficientBarLocalizationDataIso S M).hom ≫
        CategoryHomology.coefficientBarDataMap
          (Functor.whiskerRight α L) :=
  CategoryHomology.coefficientBarLocalizationDataIso_hom_naturality S α

example (α : M ⟶ N) :
    Functor.whiskerRight
          (CategoryHomology.coefficientBarSimplicialMap α) L ≫
        (CategoryHomology.coefficientBarLocalizationSimplicialIso S N).hom =
      (CategoryHomology.coefficientBarLocalizationSimplicialIso S M).hom ≫
        CategoryHomology.coefficientBarSimplicialMap
          (Functor.whiskerRight α L) :=
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality
    S α

example (α : M ⟶ N) (k : ℕ) :
    ((SimplicialObject.Data.mapFunctor L).map
          (CategoryHomology.coefficientBarDataMap α) ≫
        (CategoryHomology.coefficientBarLocalizationDataIso S N).hom).app k =
      ((CategoryHomology.coefficientBarLocalizationDataIso S M).hom ≫
        CategoryHomology.coefficientBarDataMap
          (Functor.whiskerRight α L)).app k :=
  congrArg (fun f => f.app k)
    (CategoryHomology.coefficientBarLocalizationDataIso_hom_naturality S α)

example :
    Functor.whiskerRight
          (CategoryHomology.coefficientBarSimplicialMap (𝟙 M)) L ≫
        (CategoryHomology.coefficientBarLocalizationSimplicialIso S M).hom =
      (CategoryHomology.coefficientBarLocalizationSimplicialIso S M).hom ≫
        CategoryHomology.coefficientBarSimplicialMap
          (Functor.whiskerRight (𝟙 M) L) :=
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality
    S (𝟙 M)

example (α : M ⟶ N) (β : N ⟶ P) :
    Functor.whiskerRight
          (CategoryHomology.coefficientBarSimplicialMap (α ≫ β)) L ≫
        (CategoryHomology.coefficientBarLocalizationSimplicialIso S P).hom =
      (CategoryHomology.coefficientBarLocalizationSimplicialIso S M).hom ≫
        CategoryHomology.coefficientBarSimplicialMap
          (Functor.whiskerRight (α ≫ β) L) :=
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality
    S (α ≫ β)

example (α : M ⟶ N) :
    ((SimplicialObject.Data.mapFunctor L).map
          (CategoryHomology.coefficientBarDataMap α) ≫
        (CategoryHomology.coefficientBarLocalizationDataIso S N).hom).app 0 =
      ((CategoryHomology.coefficientBarLocalizationDataIso S M).hom ≫
        CategoryHomology.coefficientBarDataMap
          (Functor.whiskerRight α L)).app 0 :=
  congrArg (fun f => f.app 0)
    (CategoryHomology.coefficientBarLocalizationDataIso_hom_naturality S α)

example (k : ℕ) :
    ((SimplicialObject.Data.mapFunctor L).map
          (CategoryHomology.coefficientBarDataMap
            (𝟙 (zeroCoefficientFunctor (C := C) (R := R)))) ≫
        (CategoryHomology.coefficientBarLocalizationDataIso S
          (zeroCoefficientFunctor (C := C) (R := R))).hom).app k =
      ((CategoryHomology.coefficientBarLocalizationDataIso S
          (zeroCoefficientFunctor (C := C) (R := R))).hom ≫
        CategoryHomology.coefficientBarDataMap
          (Functor.whiskerRight
            (𝟙 (zeroCoefficientFunctor (C := C) (R := R))) L)).app k :=
  congrArg (fun f => f.app k)
    (CategoryHomology.coefficientBarLocalizationDataIso_hom_naturality
      S (𝟙 (zeroCoefficientFunctor (C := C) (R := R))))

example (α : M ⟶ N) :
    Functor.whiskerRight
          (CategoryHomology.coefficientBarSimplicialMap α)
          (ModuleCat.localizedModuleFunctor (⊥ : Submonoid R)) ≫
        (CategoryHomology.coefficientBarLocalizationSimplicialIso
          (⊥ : Submonoid R) N).hom =
      (CategoryHomology.coefficientBarLocalizationSimplicialIso
          (⊥ : Submonoid R) M).hom ≫
        CategoryHomology.coefficientBarSimplicialMap
          (Functor.whiskerRight α
            (ModuleCat.localizedModuleFunctor (⊥ : Submonoid R))) :=
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality
    (⊥ : Submonoid R) α

section SmallCategories

variable {R₀ : Type} [CommRing R₀]
  (S₀ : Submonoid R₀)

example {M₀ N₀ : Discrete PUnit ⥤ ModuleCat R₀} (α : M₀ ⟶ N₀) :=
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality
    S₀ α

example {M₀ N₀ : Discrete PEmpty ⥤ ModuleCat R₀} (α : M₀ ⟶ N₀) :=
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality
    S₀ α

end SmallCategories

example (S₀ : Submonoid (ZMod 1))
    {M₀ N₀ : Discrete PUnit ⥤ ModuleCat (ZMod 1)}
    (α : M₀ ⟶ N₀) :=
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality
    S₀ α

#print axioms
  CategoryHomology.coefficientBarLocalizationDataIso_hom_naturality
#print axioms
  CategoryHomology.coefficientBarLocalizationSimplicialIso_hom_naturality

end CategoryTheory.CategoryHomologyLocalizationSimplicialNaturalityTests

end
