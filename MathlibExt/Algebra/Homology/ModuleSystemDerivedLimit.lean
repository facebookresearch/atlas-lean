/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemModelLocalization

/-!
# Actual unbounded Rlim units for inverse systems of modules

The actual cochain-model localization and Guitart proof earns the native
unbounded derivability structure for ℕᵒᵖ⥤ModuleCat R. The existing native
total right-derived inverse limit and its original unit are therefore bound
without an unproved global model condition.

The original universal comparison and native holim localization factor give
an earned natural realization on every actual system complex. Its unit factor
is the original strict-limit-to-native-holim map. Native K-injectivity earns
the strict-limit computation unit, including the constructed genuinely
unbounded model complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.ModuleSystemDerivedLimit

universe u

variable (R : Type u) [Ring R]

abbrev Sys := InverseSystemSmartKInjectives.Sys R

local instance : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard
local instance : HasDerivedCategory (Sys R) := HasDerivedCategory.standard
local instance : EnoughInjectives (Sys R) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : (InverseSystemUnboundedDerivedHolim.modelLocalizer
    (C := ModuleCat.{u} R)).IsRightDerivabilityStructure :=
  InverseSystemModelLocalization.model_isRightDerivabilityStructure R

/-- The actual native total right-derived inverse limit, with its model
derivability input now earned for these module systems. -/
abbrev derivedLimit : DerivedCategory (Sys R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  InverseSystemUnboundedDerivedHolim.derivedLimit (C := ModuleCat.{u} R)

/-- The actual original native right-derived unit of strict inverse limit. -/
abbrev unit (I : CochainComplex (Sys R) ℤ) :
    DerivedCategory.Q.obj (InverseSystemInjectiveModels.strict I) ⟶
      (derivedLimit R).obj (DerivedCategory.Q.obj I) :=
  (InverseSystemUnboundedDerivedHolim.unit (C := ModuleCat.{u} R)).app I

def realizationNatIso : DerivedCategory.Q ⋙ derivedLimit R ≅
    InverseSystemUnboundedDerivedHolim.holimQ (C := ModuleCat.{u} R) :=
  isoWhiskerLeft DerivedCategory.Q
    (asIso (InverseSystemUnboundedDerivedHolim.comparison (C := ModuleCat.{u} R))) ≪≫
    InverseSystemUnboundedDerivedHolim.holimFactor (C := ModuleCat.{u} R)

def realization (I : CochainComplex (Sys R) ℤ) :
    (derivedLimit R).obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)) :=
  (realizationNatIso R).app I

/-- The earned realization retains precisely the original actual comparison unit. -/
@[reassoc]
theorem unit_realization (I : CochainComplex (Sys R) ℤ) :
    unit R I ≫ (realization R I).hom =
      DerivedCategory.Q.map (InverseSystemInjectiveModels.comparison I) :=
  InverseSystemUnboundedDerivedHolim.unit_comparison_factor I

/-- Actual native Rlim and original native holim maps are natural under the
earned realization, for actual unbounded system cochain maps. -/
@[reassoc]
theorem realization_naturality {I J : CochainComplex (Sys R) ℤ} (f : I ⟶ J) :
    (derivedLimit R).map (DerivedCategory.Q.map f) ≫ (realization R J).hom =
      (realization R I).hom ≫ DerivedCategory.Q.map
        (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap f)) :=
  (realizationNatIso R).hom.naturality f

/-- The actual native unbounded right-derived unit computes K-injective
system complexes through the now earned model derivability structure. -/
theorem unit_isIso_of_isKInjective (I : CochainComplex (Sys R) ℤ) [I.IsKInjective] :
    IsIso (unit R I) := InverseSystemUnboundedDerivedHolim.unit_isIso_of_isKInjective I

def computationIso (I : CochainComplex (Sys R) ℤ) [I.IsKInjective] :
    DerivedCategory.Q.obj (InverseSystemInjectiveModels.strict I) ≅
      (derivedLimit R).obj (DerivedCategory.Q.obj I) := by
  haveI := unit_isIso_of_isKInjective R I
  exact asIso (unit R I)

/-- Every actual smart-truncation model, including unbounded ones, computes
this same native right-derived unit. -/
theorem unit_generated_isIso (I : CochainComplex (Sys R) ℤ) :
    IsIso (unit R (InverseSystemSmartKInjectives.model R I)) := by
  haveI := (InverseSystemSmartKInjectives.replacement R I).isKInjective
  exact unit_isIso_of_isKInjective R _

abbrev homologyFunctor (q : ℤ) : DerivedCategory (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  HomologicalComplexUpToQuasiIso.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) q

def strictHomologyIso (I : CochainComplex (Sys R) ℤ) (q : ℤ) :
    (homologyFunctor R q).obj (DerivedCategory.Q.obj (InverseSystemInjectiveModels.strict I)) ≅
      (InverseSystemInjectiveModels.strict I).homology q :=
  (HomologicalComplexUpToQuasiIso.homologyFunctorFactors (ModuleCat.{u} R)
    (ComplexShape.up ℤ) q).app (InverseSystemInjectiveModels.strict I)

/-- The actual native Rlim homology comparison is obtained from the earned
realization and the canonical native cochain homology factor. -/
def homologyRealization (I : CochainComplex (Sys R) ℤ) (q : ℤ) :
    (homologyFunctor R q).obj ((derivedLimit R).obj (DerivedCategory.Q.obj I)) ≅
      (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)).homology q :=
  (homologyFunctor R q).mapIso (realization R I) ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors (ModuleCat.{u} R)
      (ComplexShape.up ℤ) q).app (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I))

/-- The actual native unit has exactly the original strict-comparison value
under this cohomology realization. -/
@[reassoc]
theorem unit_homologyRealization (I : CochainComplex (Sys R) ℤ) (q : ℤ) :
    (homologyFunctor R q).map (unit R I) ≫ (homologyRealization R I q).hom =
      (strictHomologyIso R I q).hom ≫ homologyMap (InverseSystemInjectiveModels.comparison I) q := by
  rw [homologyRealization, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, unit_realization]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors (ModuleCat.{u} R)
    (ComplexShape.up ℤ) q).hom.naturality (InverseSystemInjectiveModels.comparison I)

/-- Actual coefficient/system cochain maps agree with the original native
holim homology maps through the earned Rlim realization. -/
@[reassoc]
theorem homologyRealization_naturality {I J : CochainComplex (Sys R) ℤ} (f : I ⟶ J) (q : ℤ) :
    (homologyFunctor R q).map ((derivedLimit R).map (DerivedCategory.Q.map f)) ≫
        (homologyRealization R J q).hom =
      (homologyRealization R I q).hom ≫
        homologyMap (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap f)) q := by
  dsimp only [homologyRealization, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, realization_naturality, Functor.map_comp, Category.assoc]
  rw [(HomologicalComplexUpToQuasiIso.homologyFunctorFactors (ModuleCat.{u} R)
    (ComplexShape.up ℤ) q).hom.naturality] <;> simp only [Category.assoc]

end CochainComplex.ModuleSystemDerivedLimit
