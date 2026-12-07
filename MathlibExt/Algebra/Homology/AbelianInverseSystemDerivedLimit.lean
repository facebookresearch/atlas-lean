/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AbelianInverseSystemModels

/-!
# The original native unbounded Rlim in arbitrary abelian coefficients

The generic inverse-system model theorem earns the original native
derivability input. The existing total right-derived inverse limit, its
actual unit, and its native holim comparison are consequently available in
every abelian coefficient category with enough injectives and exact
countable products. This file consumes those original values.

The realization and its homology formulas retain the original strict-limit
augmentation and the actual native tower maps. Computation is earned on
K-injective system complexes. On an arbitrary original complex its precise
condition remains quasi-isomorphy of the actual strict-limit comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.AbelianInverseSystemDerivedLimit

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

abbrev Sys := ℕᵒᵖ ⥤ C

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : (InverseSystemUnboundedDerivedHolim.modelLocalizer
    (C := C)).IsRightDerivabilityStructure :=
  AbelianInverseSystemModels.model_isRightDerivabilityStructure

/-- The original native total right-derived inverse limit is retained. -/
abbrev derivedLimit := InverseSystemUnboundedDerivedHolim.derivedLimit (C := C)
abbrev unitNat := InverseSystemUnboundedDerivedHolim.unit (C := C)
abbrev unit (I : CochainComplex (Sys (C := C)) ℤ) := (unitNat (C := C)).app I

def realizationNatIso : DerivedCategory.Q ⋙ derivedLimit (C := C) ≅
    InverseSystemUnboundedDerivedHolim.holimQ (C := C) :=
  isoWhiskerLeft DerivedCategory.Q
    (asIso (InverseSystemUnboundedDerivedHolim.comparison (C := C))) ≪≫
    InverseSystemUnboundedDerivedHolim.holimFactor (C := C)

def realization (I : CochainComplex (Sys (C := C)) ℤ) :
    (derivedLimit (C := C)).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)) :=
  (realizationNatIso (C := C)).app I

@[reassoc]
theorem unit_realization (I : CochainComplex (Sys (C := C)) ℤ) :
    unit I ≫ (realization I).hom =
      DerivedCategory.Q.map (InverseSystemInjectiveModels.comparison I) :=
  InverseSystemUnboundedDerivedHolim.unit_comparison_factor I

@[reassoc]
theorem realization_naturality {I J : CochainComplex (Sys (C := C)) ℤ} (f : I ⟶ J) :
    (derivedLimit (C := C)).map (DerivedCategory.Q.map f) ≫ (realization J).hom =
      (realization I).hom ≫ DerivedCategory.Q.map
        (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap f)) :=
  (realizationNatIso (C := C)).hom.naturality f

/-- This boundary is an earned characterization of computation on the
original complex, rather than an assertion that ordinary limit is exact. -/
theorem unit_isIso_iff_comparison (I : CochainComplex (Sys (C := C)) ℤ) :
    IsIso (unit I) ↔ QuasiIso (InverseSystemInjectiveModels.comparison I) := by
  constructor
  · intro h
    haveI := h
    haveI : IsIso (DerivedCategory.Q.map (InverseSystemInjectiveModels.comparison I)) := by
      rw [← unit_realization I]
      infer_instance
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso (InverseSystemInjectiveModels.comparison I)).mp
      inferInstance
  · intro h
    haveI := h
    exact IsIso.of_isIso_fac_right (unit_realization I)

theorem unit_isIso_of_isKInjective (I : CochainComplex (Sys (C := C)) ℤ) [I.IsKInjective] :
    IsIso (unit I) := InverseSystemUnboundedDerivedHolim.unit_isIso_of_isKInjective I

def computationIso (I : CochainComplex (Sys (C := C)) ℤ) [I.IsKInjective] :
    DerivedCategory.Q.obj (InverseSystemInjectiveModels.strict I) ≅
      (derivedLimit (C := C)).obj (DerivedCategory.Q.obj I) := by
  haveI := unit_isIso_of_isKInjective I
  exact asIso (unit I)

theorem unit_generated_isIso (I : CochainComplex (Sys (C := C)) ℤ) :
    IsIso (unit (AbelianInverseSystemModels.model I)) := by
  haveI := (AbelianInverseSystemModels.replacement I).isKInjective
  exact unit_isIso_of_isKInjective _

abbrev homologyFunctor (q : ℤ) :=
  HomologicalComplexUpToQuasiIso.homologyFunctor C (ComplexShape.up ℤ) q

def homologyRealization (I : CochainComplex (Sys (C := C)) ℤ) (q : ℤ) :
    (homologyFunctor (C := C) q).obj ((derivedLimit (C := C)).obj (DerivedCategory.Q.obj I)) ≅
      (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)).homology q :=
  (homologyFunctor (C := C) q).mapIso (realization I) ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C (ComplexShape.up ℤ) q).app
      (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I))

@[reassoc]
theorem unit_homologyRealization (I : CochainComplex (Sys (C := C)) ℤ) (q : ℤ) :
    (homologyFunctor (C := C) q).map (unit I) ≫ (homologyRealization I q).hom =
      (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C (ComplexShape.up ℤ) q).hom.app
          (InverseSystemInjectiveModels.strict I) ≫
        homologyMap (InverseSystemInjectiveModels.comparison I) q := by
  rw [homologyRealization, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, unit_realization]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C
    (ComplexShape.up ℤ) q).hom.naturality (InverseSystemInjectiveModels.comparison I)

@[reassoc]
theorem homologyRealization_naturality {I J : CochainComplex (Sys (C := C)) ℤ}
    (f : I ⟶ J) (q : ℤ) :
    (homologyFunctor (C := C) q).map ((derivedLimit (C := C)).map (DerivedCategory.Q.map f)) ≫
        (homologyRealization J q).hom =
      (homologyRealization I q).hom ≫
        homologyMap (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap f)) q := by
  dsimp only [homologyRealization, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, realization_naturality, Functor.map_comp, Category.assoc]
  rw [(HomologicalComplexUpToQuasiIso.homologyFunctorFactors C
    (ComplexShape.up ℤ) q).hom.naturality] <;> simp only [Category.assoc]

end CochainComplex.AbelianInverseSystemDerivedLimit
