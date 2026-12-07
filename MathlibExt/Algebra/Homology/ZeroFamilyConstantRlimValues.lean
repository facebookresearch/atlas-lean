/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroFamilyConstantMaps

/-!
# Actual unbounded constant-family Rlim and holim computations

The original native Rlim unit is invertible on the actual constant-system
injective zero family by its earned product K-injectivity. The strict
constant-limit projection therefore computes the original zero family
itself. Canonical native homology factors give its original value in every
integer degree and retain the actual family maps.

The existing original Rlim/holim realization transfers these values to
the native product-difference holim. Its strict-to-holim comparison is
quasi-isomorphic by the original unit criterion, and the actual comparison
and holim maps have the same literal degree values. No desired replacement,
holim isomorphism or quasi-isomorphism is a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroFamilyConstantRlimValues

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance

abbrev H (q : ℤ) := AbelianInverseSystemDerivedLimit.homologyFunctor (C := C) q

variable (X : ℤ → C) [∀ q : ℤ, Injective (X q)]

local instance degree_injective (q : ℤ) : Injective ((ZeroFamilyConstantModels.complex X).X q) :=
  SequentialConstantAdjunction.constant_injective (X q)
local instance : (ZeroFamilyConstantModels.complex X).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family X)

def valueIso : (AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).obj
    (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X)) ≅
      DerivedCategory.Q.obj (ZeroDifferentialFamily.complex X) :=
  (AbelianInverseSystemDerivedLimit.computationIso (ZeroFamilyConstantModels.complex X)).symm ≪≫
    DerivedCategory.Q.mapIso (ZeroFamilyConstantValues.strictIso X)

@[reassoc]
theorem unit_value : AbelianInverseSystemDerivedLimit.unit (ZeroFamilyConstantModels.complex X) ≫
    (valueIso X).hom = DerivedCategory.Q.map (ZeroFamilyConstantValues.strictIso X).hom := by
  simp only [valueIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    AbelianInverseSystemDerivedLimit.computationIso, asIso_inv,
    IsIso.hom_inv_id_assoc]

def homologyValueIso (q : ℤ) : (H (C := C) q).obj
    ((AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).obj
      (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X))) ≅ X q :=
  (H (C := C) q).mapIso (valueIso X) ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C (ComplexShape.up ℤ) q).app
      (ZeroDifferentialFamily.complex X) ≪≫ ZeroDifferentialFamily.homologyIso X q

@[reassoc]
theorem unit_homology_value (q : ℤ) :
    (H (C := C) q).map (AbelianInverseSystemDerivedLimit.unit (ZeroFamilyConstantModels.complex X)) ≫
        (homologyValueIso X q).hom =
      (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C (ComplexShape.up ℤ) q).hom.app
          (InverseSystemInjectiveModels.strict (ZeroFamilyConstantModels.complex X)) ≫
        homologyMap (ZeroFamilyConstantValues.strictIso X).hom q ≫
        (ZeroDifferentialFamily.homologyIso X q).hom := by
  dsimp only [homologyValueIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, unit_value,
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C
      (ComplexShape.up ℤ) q).hom.naturality_assoc]

def holimValueIso (q : ℤ) :
    (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower
      (ZeroFamilyConstantModels.complex X))).homology q ≅ X q :=
  (AbelianInverseSystemDerivedLimit.homologyRealization (ZeroFamilyConstantModels.complex X) q).symm ≪≫
    homologyValueIso X q

/-- The original strict-to-holim map is quasi-isomorphic because its
original native unit computes this actual K-injective system complex. -/
theorem comparison_quasiIso :
    QuasiIso (InverseSystemInjectiveModels.comparison (ZeroFamilyConstantModels.complex X)) :=
  (AbelianInverseSystemDerivedLimit.unit_isIso_iff_comparison _).mp
    (ZeroFamilyConstantModels.Rlim_unit_isIso X)

@[reassoc]
theorem comparison_value (q : ℤ) :
    homologyMap (InverseSystemInjectiveModels.comparison (ZeroFamilyConstantModels.complex X)) q ≫
        (holimValueIso X q).hom =
      homologyMap (ZeroFamilyConstantValues.strictIso X).hom q ≫
        (ZeroDifferentialFamily.homologyIso X q).hom := by
  apply (cancel_epi (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C
    (ComplexShape.up ℤ) q).hom.app
      (InverseSystemInjectiveModels.strict (ZeroFamilyConstantModels.complex X))).1
  rw [← AbelianInverseSystemDerivedLimit.unit_homologyRealization_assoc]
  simp only [holimValueIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact unit_homology_value X q

variable {X} {Y : ℤ → C} [∀ q : ℤ, Injective (Y q)]

local instance degree_injective_Y (q : ℤ) : Injective ((ZeroFamilyConstantModels.complex Y).X q) :=
  SequentialConstantAdjunction.constant_injective (Y q)
local instance : (ZeroFamilyConstantModels.complex Y).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family Y)

@[reassoc]
theorem map_value (f : ∀ q, X q ⟶ Y q) :
    (AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).map
        (DerivedCategory.Q.map (ZeroFamilyConstantMaps.map f)) ≫ (valueIso Y).hom =
      (valueIso X).hom ≫ DerivedCategory.Q.map (ZeroDifferentialFamily.map f) := by
  haveI := ZeroFamilyConstantModels.Rlim_unit_isIso X
  apply (cancel_epi (AbelianInverseSystemDerivedLimit.unit (ZeroFamilyConstantModels.complex X))).1
  rw [← Category.assoc, ← (AbelianInverseSystemDerivedLimit.unitNat (C := C)).naturality
    (ZeroFamilyConstantMaps.map f), Category.assoc, unit_value, unit_value_assoc]
  rw [← DerivedCategory.Q.map_comp, ZeroFamilyConstantMaps.strict_map_value,
    DerivedCategory.Q.map_comp]

@[reassoc]
theorem homology_map_value (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    (H (C := C) q).map ((AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).map
        (DerivedCategory.Q.map (ZeroFamilyConstantMaps.map f))) ≫ (homologyValueIso Y q).hom =
      (homologyValueIso X q).hom ≫ f q := by
  dsimp only [homologyValueIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, map_value, Functor.map_comp, Category.assoc,
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors C
      (ComplexShape.up ℤ) q).hom.naturality_assoc, ZeroDifferentialFamilyMaps.homology_map]
  simp only [Category.assoc]

@[reassoc]
theorem holim_map_value (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    homologyMap (sequentialHomotopyLimitMap
        (InverseSystemInjectiveModels.towerMap (ZeroFamilyConstantMaps.map f))) q ≫
        (holimValueIso Y q).hom = (holimValueIso X q).hom ≫ f q := by
  apply (cancel_epi (AbelianInverseSystemDerivedLimit.homologyRealization
    (ZeroFamilyConstantModels.complex X) q).hom).1
  rw [← AbelianInverseSystemDerivedLimit.homologyRealization_naturality_assoc]
  simp only [holimValueIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact homology_map_value f q

end CochainComplex.ZeroFamilyConstantRlimValues
