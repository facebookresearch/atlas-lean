/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialDerivedAdjointComparison

/-!
# Original unit and homology values of derived adjoint transport on models

On an actual system K-injective complex, strict inverse limit is K-injective
through its exact constant left adjoint, and pointwise right coefficients
are K-injective through their exact left adjoint. The two original composed
units therefore compute these original complexes. Their factor through the
earned Rlim transport fixes the actual comparison map.

Canonical native homology factors give its precise homology readout. The
map is the original ordinary coefficient-limit cochain map between the two
computed source complexes, rather than an assumed homology identification.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialDerivedAdjointModels

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance : CountableAB4Star (ℕᵒᵖ ⥤ D) where
  ofShape J := by infer_instance

abbrev leftComplex (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :=
  ((SequentialDerivedAdjointComparison.limC (C := C) ⋙ F).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
abbrev rightComplex (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :=
  ((SequentialDerivedAdjointComparison.sysF (F := F) ⋙
    SequentialDerivedAdjointComparison.limD (D := D)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I

/-- The original left composed unit computes an actual system K-injective
because strict inverse limit transports that model property. -/
theorem leftUnit_isIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    IsIso ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app I) := by
  haveI := SequentialAdjointModelData.limit_isKInjective I
  haveI := UnboundedRightDerived.unit_isIso_of_isKInjective F
    (((SequentialDerivedAdjointComparison.limC (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  haveI := UnboundedRightDerived.unit_isIso_of_isKInjective
    (SequentialDerivedAdjointComparison.limC (C := C)) I
  rw [UnboundedRightDerivedComposition.unitNat_app]
  infer_instance

theorem rightUnit_isIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    IsIso ((SequentialDerivedAdjointComparison.rightUnit (F := F)).app I) := by
  haveI := SequentialAdjointModelData.systems_isKInjective adj I
  haveI := UnboundedRightDerived.unit_isIso_of_isKInjective
    (SequentialDerivedAdjointComparison.limD (D := D))
    (((SequentialDerivedAdjointComparison.sysF (F := F)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  haveI := UnboundedRightDerived.unit_isIso_of_isKInjective
    (SequentialDerivedAdjointComparison.sysF (F := F)) I
  rw [UnboundedRightDerivedComposition.unitNat_app]
  infer_instance

/-- The actual model comparison is uniquely the original unit inverse,
ordinary coefficient-limit map and original target unit. -/
theorem comparison_model_value (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    (SequentialDerivedAdjointComparison.comparison adj).hom.app (DerivedCategory.Q.obj I) =
      inv ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app I) ≫
        (SequentialDerivedAdjointComparison.strictCoefficientIso adj).hom.app I ≫
        (SequentialDerivedAdjointComparison.rightUnit (F := F)).app I := by
  haveI := leftUnit_isIso (F := F) I
  apply (cancel_epi ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app I)).1
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  exact NatTrans.congr_app (SequentialDerivedAdjointComparison.unit_factor adj) I

abbrev homologyFunctor (q : ℤ) := HomologicalComplexUpToQuasiIso.homologyFunctor D (ComplexShape.up ℤ) q

def leftHomologyIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] (q : ℤ) :
    (homologyFunctor (D := D) q).obj
        ((SequentialDerivedAdjointComparison.RlimC (C := C) ⋙
          SequentialDerivedAdjointComparison.RF (F := F)).obj (DerivedCategory.Q.obj I)) ≅
      (leftComplex (F := F) I).homology q := by
  haveI := leftUnit_isIso (F := F) I
  exact ((homologyFunctor (D := D) q).mapIso
    (asIso ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app I))).symm ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).app (leftComplex I)

def rightHomologyIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] (q : ℤ) :
    (homologyFunctor (D := D) q).obj
        ((SequentialDerivedAdjointComparison.RsysF (F := F) ⋙
          SequentialDerivedAdjointComparison.RlimD (D := D)).obj (DerivedCategory.Q.obj I)) ≅
      (rightComplex (F := F) I).homology q := by
  haveI := rightUnit_isIso adj I
  exact ((homologyFunctor (D := D) q).mapIso
    (asIso ((SequentialDerivedAdjointComparison.rightUnit (F := F)).app I))).symm ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).app (rightComplex I)

/-- Canonical native homology factors retain the literal original
coefficient-limit map under the earned model computations. -/
@[reassoc]
theorem homology_model_value (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] (q : ℤ) :
    (homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.comparison adj).hom.app (DerivedCategory.Q.obj I)) ≫
        (rightHomologyIso adj I q).hom =
      (leftHomologyIso (F := F) I q).hom ≫
        homologyMap ((SequentialDerivedAdjointComparison.cochainCoefficientIso adj).hom.app I) q := by
  haveI := leftUnit_isIso (F := F) I
  haveI := rightUnit_isIso adj I
  rw [comparison_model_value adj I]
  dsimp only [leftHomologyIso, rightHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, asIso_inv]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, IsIso.hom_inv_id, Functor.map_id, Category.id_comp]
  rw [(HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality] <;> simp only [Category.assoc]

end CochainComplex.SequentialDerivedAdjointModels
