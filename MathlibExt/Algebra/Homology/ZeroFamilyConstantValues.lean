/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroFamilyConstantModels

/-!
# Direct original cohomology values of unbounded constant-family transport

The actual constant limit projection gives the original degree objects in
the strict inverse limit of a zero family. Native cochain composition and
additive coefficient maps then identify the original computed source
complex with the zero family of the original coefficient objects.

The two original native composed-unit homology factors give direct values
on both derived-limit orders. The actual public model comparison formula
proves their equality through the original coefficient-limit cochain map.
No output cohomology chart is a mathematical hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.ZeroFamilyConstantValues

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance

/-- The actual degreewise strict limit is the original constant cone projection. -/
def strictIso (X : ℤ → C) : InverseSystemInjectiveModels.strict (ZeroFamilyConstantModels.complex X) ≅
    ZeroDifferentialFamily.complex X :=
  Hom.isoOfComponents (fun q => SequentialConstantAdjunction.limitIso (X q))
    (fun _ _ _ => by simp [ZeroFamilyConstantModels.complex, ZeroDifferentialFamily.complex])

variable {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (X : ℤ → C) [∀ q : ℤ, Injective (X q)]

local instance degree_injective (q : ℤ) : Injective ((ZeroFamilyConstantModels.complex X).X q) :=
  SequentialConstantAdjunction.constant_injective (X q)
local instance : (ZeroFamilyConstantModels.complex X).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family X)

def sourceComplexIso : SequentialDerivedAdjointModels.leftComplex (F := F)
    (ZeroFamilyConstantModels.complex X) ≅ ZeroDifferentialFamily.complex (fun q => F.obj (X q)) :=
  (UnboundedRightDerivedComposition.cochainComposition
      (SequentialDerivedAdjointComparison.limC (C := C)) F).symm.app (ZeroFamilyConstantModels.complex X) ≪≫
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (strictIso X) ≪≫
    ZeroDifferentialFamilyMaps.coefficientIso F X

def sourceHomologyIso (q : ℤ) :
    (SequentialDerivedAdjointModels.leftComplex (F := F) (ZeroFamilyConstantModels.complex X)).homology q ≅
      F.obj (X q) :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) q).mapIso (sourceComplexIso (F := F) X) ≪≫
    ZeroDifferentialFamily.homologyIso (fun q => F.obj (X q)) q

def leftValueIso (q : ℤ) :=
  SequentialDerivedAdjointModels.leftHomologyIso (F := F) (ZeroFamilyConstantModels.complex X) q ≪≫
    sourceHomologyIso (F := F) X q

def rightValueIso (q : ℤ) :=
  SequentialDerivedAdjointModels.rightHomologyIso adj (ZeroFamilyConstantModels.complex X) q ≪≫
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) q).mapIso
      ((SequentialDerivedAdjointComparison.cochainCoefficientIso adj).app
        (ZeroFamilyConstantModels.complex X))).symm ≪≫ sourceHomologyIso (F := F) X q

/-- The actual comparison has the original coefficient value in every
unbounded integer degree under the two earned computations. -/
@[reassoc]
theorem comparison_value (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.comparison adj).hom.app
          (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X))) ≫
        (rightValueIso adj X q).hom = (leftValueIso (F := F) X q).hom := by
  dsimp only [rightValueIso, leftValueIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc, SequentialDerivedAdjointModels.homology_model_value]
  simp only [Category.assoc, ← homologyMap_comp, Iso.hom_inv_id_app,
    homologyMap_id, Category.id_comp]

end CochainComplex.ZeroFamilyConstantValues
