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
  MathlibExt.CategoryTheory.CategoryHomology.LocalizationObjectNaturality

/-! # Tests for degreewise coefficient-bar localization naturality -/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace CategoryTheory.CategoryHomologyLocalizationObjectNaturalityTests

variable {C : Type u} [Category.{u} C]
  {R : Type u} [CommRing R]
  (S : Submonoid R)
  {M N P : C ⥤ ModuleCat.{u} R}

local notation "L" => ModuleCat.localizedModuleFunctor S

private noncomputable def zeroCoefficientFunctor :
    C ⥤ ModuleCat.{u} R :=
  (Functor.const C).obj (ModuleCat.of R PUnit)

#check CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality

example (α : M ⟶ N) (k : ℕ) :
    (L).map (CategoryHomology.coefficientBarMap α k) ≫
        (CategoryHomology.coefficientBarLocalizationObjIso S N k).hom =
      (CategoryHomology.coefficientBarLocalizationObjIso S M k).hom ≫
        CategoryHomology.coefficientBarMap
          (Functor.whiskerRight α L) k :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S α k

example (k : ℕ) :
    (L).map (CategoryHomology.coefficientBarMap (𝟙 M) k) ≫
        (CategoryHomology.coefficientBarLocalizationObjIso S M k).hom =
      (CategoryHomology.coefficientBarLocalizationObjIso S M k).hom ≫
        CategoryHomology.coefficientBarMap
          (Functor.whiskerRight (𝟙 M) L) k :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S (𝟙 M) k

example (α : M ⟶ N) (β : N ⟶ P) (k : ℕ) :
    (L).map (CategoryHomology.coefficientBarMap (α ≫ β) k) ≫
        (CategoryHomology.coefficientBarLocalizationObjIso S P k).hom =
      (CategoryHomology.coefficientBarLocalizationObjIso S M k).hom ≫
        CategoryHomology.coefficientBarMap
          (Functor.whiskerRight (α ≫ β) L) k :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S (α ≫ β) k

example (α : M ⟶ N) :
    (L).map (CategoryHomology.coefficientBarMap α 0) ≫
        (CategoryHomology.coefficientBarLocalizationObjIso S N 0).hom =
      (CategoryHomology.coefficientBarLocalizationObjIso S M 0).hom ≫
        CategoryHomology.coefficientBarMap
          (Functor.whiskerRight α L) 0 :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S α 0

example (k : ℕ) :
    (L).map (CategoryHomology.coefficientBarMap
          (𝟙 (zeroCoefficientFunctor (C := C) (R := R))) k) ≫
        (CategoryHomology.coefficientBarLocalizationObjIso S
          (zeroCoefficientFunctor (C := C) (R := R)) k).hom =
      (CategoryHomology.coefficientBarLocalizationObjIso S
          (zeroCoefficientFunctor (C := C) (R := R)) k).hom ≫
        CategoryHomology.coefficientBarMap
          (Functor.whiskerRight
            (𝟙 (zeroCoefficientFunctor (C := C) (R := R))) L) k :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S (𝟙 (zeroCoefficientFunctor (C := C) (R := R))) k

example (α : M ⟶ N) (k : ℕ) :
    (ModuleCat.localizedModuleFunctor (⊥ : Submonoid R)).map
          (CategoryHomology.coefficientBarMap α k) ≫
        (CategoryHomology.coefficientBarLocalizationObjIso
          (⊥ : Submonoid R) N k).hom =
      (CategoryHomology.coefficientBarLocalizationObjIso
          (⊥ : Submonoid R) M k).hom ≫
        CategoryHomology.coefficientBarMap
          (Functor.whiskerRight α
            (ModuleCat.localizedModuleFunctor (⊥ : Submonoid R))) k :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    (⊥ : Submonoid R) α k

section SmallCategories

variable {R₀ : Type} [CommRing R₀]
  (S₀ : Submonoid R₀)

example {M₀ N₀ : Discrete PUnit ⥤ ModuleCat R₀}
    (α : M₀ ⟶ N₀) (k : ℕ) :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S₀ α k

example {M₀ N₀ : Discrete PEmpty ⥤ ModuleCat R₀}
    (α : M₀ ⟶ N₀) (k : ℕ) :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S₀ α k

end SmallCategories

example (S₀ : Submonoid (ZMod 1))
    {M₀ N₀ : Discrete PUnit ⥤ ModuleCat (ZMod 1)}
    (α : M₀ ⟶ N₀) (k : ℕ) :=
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality
    S₀ α k

#print axioms
  CategoryHomology.coefficientBarLocalizationObjIso_hom_naturality

end CategoryTheory.CategoryHomologyLocalizationObjectNaturalityTests

end
