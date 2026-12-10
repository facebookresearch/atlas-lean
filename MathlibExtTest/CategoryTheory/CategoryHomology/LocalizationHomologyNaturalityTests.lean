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
  MathlibExt.CategoryTheory.CategoryHomology.LocalizationHomologyNaturality

/-! # Tests for localized category-homology naturality -/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace CategoryTheory.CategoryHomologyLocalizationHomologyNaturalityTests

variable {C : Type u} [Category.{u} C]
  {R : Type u} [CommRing R]
  (S : Submonoid R)
  {M N P : C ⥤ ModuleCat.{u} R}

local notation "L" => ModuleCat.localizedModuleFunctor S

private noncomputable def zeroCoefficientFunctor :
    C ⥤ ModuleCat.{u} R :=
  (Functor.const C).obj (ModuleCat.of R PUnit)

#check CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality

example (α : M ⟶ N) (n : ℕ) :
    (L).map
          ((CategoryHomology.homologyWithCoefficientsFunctor
            (C := C) (A := ModuleCat.{u} R) n).map α) ≫
        (CategoryHomology.homologyWithCoefficientsLocalizationIso
          S N n).hom =
      (CategoryHomology.homologyWithCoefficientsLocalizationIso S M n).hom ≫
        (CategoryHomology.homologyWithCoefficientsFunctor
          (C := C) (A := ModuleCat.{u} (Localization S)) n).map
            (Functor.whiskerRight α L) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S α n

example (n : ℕ) :
    (L).map
          ((CategoryHomology.homologyWithCoefficientsFunctor
            (C := C) (A := ModuleCat.{u} R) n).map (𝟙 M)) ≫
        (CategoryHomology.homologyWithCoefficientsLocalizationIso
          S M n).hom =
      (CategoryHomology.homologyWithCoefficientsLocalizationIso S M n).hom ≫
        (CategoryHomology.homologyWithCoefficientsFunctor
          (C := C) (A := ModuleCat.{u} (Localization S)) n).map
            (Functor.whiskerRight (𝟙 M) L) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S (𝟙 M) n

example (α : M ⟶ N) (β : N ⟶ P) (n : ℕ) :
    (L).map
          ((CategoryHomology.homologyWithCoefficientsFunctor
            (C := C) (A := ModuleCat.{u} R) n).map (α ≫ β)) ≫
        (CategoryHomology.homologyWithCoefficientsLocalizationIso
          S P n).hom =
      (CategoryHomology.homologyWithCoefficientsLocalizationIso S M n).hom ≫
        (CategoryHomology.homologyWithCoefficientsFunctor
          (C := C) (A := ModuleCat.{u} (Localization S)) n).map
            (Functor.whiskerRight (α ≫ β) L) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S (α ≫ β) n

example (α : M ⟶ N) :
    (L).map
          ((CategoryHomology.homologyWithCoefficientsFunctor
            (C := C) (A := ModuleCat.{u} R) 0).map α) ≫
        (CategoryHomology.homologyWithCoefficientsLocalizationIso
          S N 0).hom =
      (CategoryHomology.homologyWithCoefficientsLocalizationIso S M 0).hom ≫
        (CategoryHomology.homologyWithCoefficientsFunctor
          (C := C) (A := ModuleCat.{u} (Localization S)) 0).map
            (Functor.whiskerRight α L) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S α 0

example (n : ℕ) :
    (L).map
          ((CategoryHomology.homologyWithCoefficientsFunctor
            (C := C) (A := ModuleCat.{u} R) n).map
              (𝟙 (zeroCoefficientFunctor (C := C) (R := R)))) ≫
        (CategoryHomology.homologyWithCoefficientsLocalizationIso S
          (zeroCoefficientFunctor (C := C) (R := R)) n).hom =
      (CategoryHomology.homologyWithCoefficientsLocalizationIso S
          (zeroCoefficientFunctor (C := C) (R := R)) n).hom ≫
        (CategoryHomology.homologyWithCoefficientsFunctor
          (C := C) (A := ModuleCat.{u} (Localization S)) n).map
            (Functor.whiskerRight
              (𝟙 (zeroCoefficientFunctor (C := C) (R := R))) L) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S (𝟙 (zeroCoefficientFunctor (C := C) (R := R))) n

example (α : M ⟶ N) (n : ℕ) :
    (ModuleCat.localizedModuleFunctor (⊥ : Submonoid R)).map
          ((CategoryHomology.homologyWithCoefficientsFunctor
            (C := C) (A := ModuleCat.{u} R) n).map α) ≫
        (CategoryHomology.homologyWithCoefficientsLocalizationIso
          (⊥ : Submonoid R) N n).hom =
      (CategoryHomology.homologyWithCoefficientsLocalizationIso
          (⊥ : Submonoid R) M n).hom ≫
        (CategoryHomology.homologyWithCoefficientsFunctor
          (C := C)
          (A := ModuleCat.{u} (Localization (⊥ : Submonoid R))) n).map
            (Functor.whiskerRight α
              (ModuleCat.localizedModuleFunctor (⊥ : Submonoid R))) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    (⊥ : Submonoid R) α n

section SmallCategories

variable {R₀ : Type} [CommRing R₀]
  (S₀ : Submonoid R₀)

example {M₀ N₀ : Discrete PUnit ⥤ ModuleCat R₀}
    (α : M₀ ⟶ N₀) (n : ℕ) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S₀ α n

example {M₀ N₀ : Discrete PEmpty ⥤ ModuleCat R₀}
    (α : M₀ ⟶ N₀) (n : ℕ) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S₀ α n

end SmallCategories

example (S₀ : Submonoid (ZMod 1))
    {M₀ N₀ : Discrete PUnit ⥤ ModuleCat (ZMod 1)}
    (α : M₀ ⟶ N₀) (n : ℕ) :=
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality
    S₀ α n

#print axioms
  CategoryHomology.homologyWithCoefficientsLocalizationIso_hom_naturality

end CategoryTheory.CategoryHomologyLocalizationHomologyNaturalityTests

end
