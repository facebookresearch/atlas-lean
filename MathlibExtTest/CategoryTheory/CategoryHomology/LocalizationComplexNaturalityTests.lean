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
  MathlibExt.CategoryTheory.CategoryHomology.LocalizationComplexNaturality

/-! # Tests for localized coefficient-bar complex naturality -/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace CategoryTheory.CategoryHomologyLocalizationComplexNaturalityTests

variable {C : Type u} [Category.{u} C]
  {R : Type u} [CommRing R]
  (S : Submonoid R)
  {M N P : C ⥤ ModuleCat.{u} R}

local notation "L" => ModuleCat.localizedModuleFunctor S
local notation "c" => ComplexShape.down ℕ

#check CategoryHomology.coefficientBarComplexLocalizationIso_hom_naturality
#check
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality

example (α : M ⟶ N) :
    ((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} R)).map
              (CategoryHomology.coefficientBarSimplicialMap α)) ≫
        (CategoryHomology.coefficientBarComplexLocalizationIso S N).hom =
      (CategoryHomology.coefficientBarComplexLocalizationIso S M).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex
          (ModuleCat.{u} (Localization S))).map
            (CategoryHomology.coefficientBarSimplicialMap
              (Functor.whiskerRight α L)) :=
  CategoryHomology.coefficientBarComplexLocalizationIso_hom_naturality S α

example (α : M ⟶ N) :
    ((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.normalizedMooreComplex
            (ModuleCat.{u} R)).map
              (CategoryHomology.coefficientBarSimplicialMap α)) ≫
        (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S N).hom =
      (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S M).hom ≫
        (AlgebraicTopology.normalizedMooreComplex
          (ModuleCat.{u} (Localization S))).map
            (CategoryHomology.coefficientBarSimplicialMap
              (Functor.whiskerRight α L)) :=
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
    S α

example (α : M ⟶ N) (k : ℕ) :
    (((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.normalizedMooreComplex
            (ModuleCat.{u} R)).map
              (CategoryHomology.coefficientBarSimplicialMap α)) ≫
        (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S N).hom).f k =
      ((CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S M).hom ≫
        (AlgebraicTopology.normalizedMooreComplex
          (ModuleCat.{u} (Localization S))).map
            (CategoryHomology.coefficientBarSimplicialMap
              (Functor.whiskerRight α L))).f k :=
  congrArg (fun f => f.f k)
    (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
      S α)

example :
    ((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.normalizedMooreComplex
            (ModuleCat.{u} R)).map
              (CategoryHomology.coefficientBarSimplicialMap (𝟙 M))) ≫
        (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S M).hom =
      (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S M).hom ≫
        (AlgebraicTopology.normalizedMooreComplex
          (ModuleCat.{u} (Localization S))).map
            (CategoryHomology.coefficientBarSimplicialMap
              (Functor.whiskerRight (𝟙 M) L)) :=
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
    S (𝟙 M)

example (α : M ⟶ N) (β : N ⟶ P) :
    ((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.normalizedMooreComplex
            (ModuleCat.{u} R)).map
              (CategoryHomology.coefficientBarSimplicialMap (α ≫ β))) ≫
        (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S P).hom =
      (CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv
          S M).hom ≫
        (AlgebraicTopology.normalizedMooreComplex
          (ModuleCat.{u} (Localization S))).map
            (CategoryHomology.coefficientBarSimplicialMap
              (Functor.whiskerRight (α ≫ β) L)) :=
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
    S (α ≫ β)

example (α : M ⟶ N) :
    ((ModuleCat.localizedModuleFunctor (⊥ : Submonoid R)).mapHomologicalComplex
        c).map
          ((AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} R)).map
              (CategoryHomology.coefficientBarSimplicialMap α)) ≫
        (CategoryHomology.coefficientBarComplexLocalizationIso
          (⊥ : Submonoid R) N).hom =
      (CategoryHomology.coefficientBarComplexLocalizationIso
          (⊥ : Submonoid R) M).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex
          (ModuleCat.{u} (Localization (⊥ : Submonoid R)))).map
            (CategoryHomology.coefficientBarSimplicialMap
              (Functor.whiskerRight α
                (ModuleCat.localizedModuleFunctor
                  (⊥ : Submonoid R)))) :=
  CategoryHomology.coefficientBarComplexLocalizationIso_hom_naturality
    (⊥ : Submonoid R) α

section SmallCategories

variable {R₀ : Type} [CommRing R₀]
  (S₀ : Submonoid R₀)

example {M₀ N₀ : Discrete PUnit ⥤ ModuleCat R₀} (α : M₀ ⟶ N₀) :=
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
    S₀ α

example {M₀ N₀ : Discrete PEmpty ⥤ ModuleCat R₀} (α : M₀ ⟶ N₀) :=
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
    S₀ α

end SmallCategories

example (S₀ : Submonoid (ZMod 1))
    {M₀ N₀ : Discrete PUnit ⥤ ModuleCat (ZMod 1)}
    (α : M₀ ⟶ N₀) :=
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
    S₀ α

#print axioms
  CategoryHomology.coefficientBarComplexLocalizationIso_hom_naturality
#print axioms
  CategoryHomology.normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality

end CategoryTheory.CategoryHomologyLocalizationComplexNaturalityTests

end
