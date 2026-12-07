/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ExactLimitDerivedUnitAgreement

/-!
# Literal native homology values without coefficient model preservation

The original left unit computes a system K-injective complex. The right
unit computes an original complex with injective system degrees through
the earned sections of its coefficient image. Canonical native homology
factors give the actual ordinary source complexes in the two derived
orders, without requiring injectivity or K-injectivity after coefficients.

The actual descended comparison has precisely the original prolonged
limit.post map under these computations. Native unit naturality also
retains every original model map. These are value formulas for the actual
derived maps, not supplied homology charts or output equalities.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitModelHomologyValues

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : PreservesFiniteLimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteLimits F
local instance : PreservesFiniteColimits (ExactSystemCoefficientUnits.sys F) :=
  ExactSystemCoefficientUnits.systems_preservesFiniteColimits F

abbrev H (q : ℤ) := HomologicalComplexUpToQuasiIso.homologyFunctor D (ComplexShape.up ℤ) q
abbrev leftComplex (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :=
  ((ExactLimitNativeDerivedComparison.leftOrdinary F).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
abbrev rightComplex (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :=
  ((ExactLimitNativeDerivedComparison.rightOrdinary F).mapHomologicalComplex (ComplexShape.up ℤ)).obj I

theorem leftUnit_isIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    IsIso ((ExactLimitDerivedUnits.leftUnit F).app I) := by
  haveI := AbelianInverseSystemDerivedLimit.unit_isIso_of_isKInjective I
  rw [ExactLimitDerivedUnits.leftUnit_app]
  infer_instance

theorem rightUnit_isIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [∀ q : ℤ, Injective (I.X q)] :
    IsIso ((ExactLimitDerivedUnits.rightUnit F).app I) := by
  haveI := ExactSystemCoefficientUnits.mapped_Rlim_unit_isIso F I
  rw [ExactLimitDerivedUnits.rightUnit_app]
  infer_instance

def leftHomologyIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] (q : ℤ) :
    (H (D := D) q).obj ((UnboundedExactLimitCoefficientDescent.left F).obj (DerivedCategory.Q.obj I)) ≅
      (leftComplex F I).homology q := by
  haveI := leftUnit_isIso F I
  exact ((H (D := D) q).mapIso (asIso ((ExactLimitDerivedUnits.leftUnit F).app I))).symm ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).app (leftComplex F I)

def rightHomologyIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [∀ q : ℤ, Injective (I.X q)] (q : ℤ) :
    (H (D := D) q).obj ((UnboundedExactLimitCoefficientDescent.right F).obj (DerivedCategory.Q.obj I)) ≅
      (rightComplex F I).homology q := by
  haveI := rightUnit_isIso F I
  exact ((H (D := D) q).mapIso (asIso ((ExactLimitDerivedUnits.rightUnit F).app I))).symm ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).app (rightComplex F I)

@[reassoc]
theorem comparison_value (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective]
    [∀ q : ℤ, Injective (I.X q)] (q : ℤ) :
    (H (D := D) q).map
        ((UnboundedExactLimitCoefficientDescent.comparison F).app (DerivedCategory.Q.obj I)) ≫
        (rightHomologyIso F I q).hom =
      (leftHomologyIso F I q).hom ≫
        homologyMap (((ExactLimitStrictCoefficientSquare.ordinary F)
          .mapHomologicalComplex (ComplexShape.up ℤ)).app I) q := by
  haveI := leftUnit_isIso F I
  haveI := rightUnit_isIso F I
  apply (cancel_epi ((H (D := D) q).map ((ExactLimitDerivedUnits.leftUnit F).app I))).1
  dsimp only [leftHomologyIso, rightHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ExactLimitDerivedUnitAgreement.unit_factor, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    Functor.map_id, Category.id_comp]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality _

@[reassoc]
theorem leftHomologyIso_naturality {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) (q : ℤ) :
    (H (D := D) q).map ((UnboundedExactLimitCoefficientDescent.left F).map (DerivedCategory.Q.map f)) ≫
        (leftHomologyIso F J q).hom =
      (leftHomologyIso F I q).hom ≫
        homologyMap (((ExactLimitNativeDerivedComparison.leftOrdinary F)
          .mapHomologicalComplex (ComplexShape.up ℤ)).map f) q := by
  haveI := leftUnit_isIso F I
  haveI := leftUnit_isIso F J
  apply (cancel_epi ((H (D := D) q).map ((ExactLimitDerivedUnits.leftUnit F).app I))).1
  dsimp only [leftHomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← (ExactLimitDerivedUnits.leftUnit F).naturality f, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    Functor.map_id, Category.id_comp]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality _

@[reassoc]
theorem rightHomologyIso_naturality {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ}
    [∀ q : ℤ, Injective (I.X q)] [∀ q : ℤ, Injective (J.X q)] (f : I ⟶ J) (q : ℤ) :
    (H (D := D) q).map ((UnboundedExactLimitCoefficientDescent.right F).map (DerivedCategory.Q.map f)) ≫
        (rightHomologyIso F J q).hom =
      (rightHomologyIso F I q).hom ≫
        homologyMap (((ExactLimitNativeDerivedComparison.rightOrdinary F)
          .mapHomologicalComplex (ComplexShape.up ℤ)).map f) q := by
  haveI := rightUnit_isIso F I
  haveI := rightUnit_isIso F J
  apply (cancel_epi ((H (D := D) q).map ((ExactLimitDerivedUnits.rightUnit F).app I))).1
  dsimp only [rightHomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← (ExactLimitDerivedUnits.rightUnit F).naturality f, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id,
    Functor.map_id, Category.id_comp]
  exact (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality _

end CochainComplex.ExactLimitModelHomologyValues
