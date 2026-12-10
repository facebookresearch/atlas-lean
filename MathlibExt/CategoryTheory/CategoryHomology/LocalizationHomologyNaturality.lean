/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import
  MathlibExt.CategoryTheory.CategoryHomology.LocalizationComplexNaturality

/-!
# Naturality of the localized category-homology comparison

The localization comparison for category homology with coefficients is
natural in the coefficient system.  This follows by applying homology to
the naturality square for normalized coefficient-bar complexes and then
using naturality of the inverse map-homology comparison.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits

universe u

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{u} C]
  {R : Type u} [CommRing R]
  (S : Submonoid R)
  {M N : C ⥤ ModuleCat.{u} R}

local notation "L" => ModuleCat.localizedModuleFunctor S
local notation "c" => ComplexShape.down ℕ

set_option maxHeartbeats 2000000 in
-- Unfolding the nested coefficient-bar, complex, homology, and localization
-- functors while aligning the two naturality squares is elaboration-heavy.
/-- The category-homology localization comparison is natural in the
coefficient system. -/
theorem homologyWithCoefficientsLocalizationIso_hom_naturality
    (α : M ⟶ N) (n : ℕ) :
    (L).map
          ((homologyWithCoefficientsFunctor
            (C := C) (A := ModuleCat.{u} R) n).map α) ≫
        (homologyWithCoefficientsLocalizationIso S N n).hom =
      (homologyWithCoefficientsLocalizationIso S M n).hom ≫
        (homologyWithCoefficientsFunctor
          (C := C) (A := ModuleCat.{u} (Localization S)) n).map
            (Functor.whiskerRight α L) := by
  let f :=
    (AlgebraicTopology.normalizedMooreComplex
      (ModuleCat.{u} R)).map (coefficientBarSimplicialMap α)
  let g :=
    (AlgebraicTopology.normalizedMooreComplex
      (ModuleCat.{u} (Localization S))).map
        (coefficientBarSimplicialMap (Functor.whiskerRight α L))
  let eM := normalizedCoefficientBarLocalizationHomotopyEquiv S M
  let eN := normalizedCoefficientBarLocalizationHomotopyEquiv S N
  have hComplex :=
    normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality S α
  change
    (((L).mapHomologicalComplex c).map f) ≫ eN.hom =
      eM.hom ≫ g at hComplex
  have hHomology := congrArg
    (fun k ↦ HomologicalComplex.homologyMap k n) hComplex
  rw [HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp] at hHomology
  have hMapHomology :=
    (HomologicalComplex.mapHomologyFunctorIso n L).inv.naturality f
  change
    (L).map (HomologicalComplex.homologyMap f n) ≫
        (HomologicalComplex.mapHomologyFunctorIso n L).inv.app
          (normalizedCoefficientBarComplex N) =
      (HomologicalComplex.mapHomologyFunctorIso n L).inv.app
          (normalizedCoefficientBarComplex M) ≫
        HomologicalComplex.homologyMap
          (((L).mapHomologicalComplex c).map f) n at hMapHomology
  change
    (L).map (HomologicalComplex.homologyMap f n) ≫
        ((HomologicalComplex.mapHomologyFunctorIso n L).app
          (normalizedCoefficientBarComplex N)).inv ≫
        HomologicalComplex.homologyMap eN.hom n =
      ((HomologicalComplex.mapHomologyFunctorIso n L).app
          (normalizedCoefficientBarComplex M)).inv ≫
        HomologicalComplex.homologyMap eM.hom n ≫
        HomologicalComplex.homologyMap g n
  calc
    _ = ((L).map (HomologicalComplex.homologyMap f n) ≫
          (HomologicalComplex.mapHomologyFunctorIso n L).inv.app
            (normalizedCoefficientBarComplex N)) ≫
        HomologicalComplex.homologyMap eN.hom n :=
      (Category.assoc _ _ _).symm
    _ = ((HomologicalComplex.mapHomologyFunctorIso n L).inv.app
          (normalizedCoefficientBarComplex M) ≫
        HomologicalComplex.homologyMap
          (((L).mapHomologicalComplex c).map f) n) ≫
        HomologicalComplex.homologyMap eN.hom n := by
      rw [hMapHomology]
    _ = (HomologicalComplex.mapHomologyFunctorIso n L).inv.app
          (normalizedCoefficientBarComplex M) ≫
        (HomologicalComplex.homologyMap
            (((L).mapHomologicalComplex c).map f) n ≫
          HomologicalComplex.homologyMap eN.hom n) :=
      Category.assoc _ _ _
    _ = (HomologicalComplex.mapHomologyFunctorIso n L).inv.app
          (normalizedCoefficientBarComplex M) ≫
        (HomologicalComplex.homologyMap eM.hom n ≫
          HomologicalComplex.homologyMap g n) := by
      rw [hHomology]
    _ = ((HomologicalComplex.mapHomologyFunctorIso n L).inv.app
          (normalizedCoefficientBarComplex M) ≫
        HomologicalComplex.homologyMap eM.hom n) ≫
        HomologicalComplex.homologyMap g n :=
      (Category.assoc _ _ _).symm

end CategoryTheory.CategoryHomology

end
