/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroFamilyConstantValueMaps
public import MathlibExt.Algebra.Homology.SequentialDerivedAdjointCoefficientMaps

/-!
# Original coefficient-component values on unbounded constant families

An actual coefficient natural transformation has its original component
on the direct strict constant-family chart. Its original native composed
unit factor and canonical homology factors give precisely that component
on the left derived order. The earned coefficient-natural derived-limit
comparison then gives it on the right order.

Both right coefficient functors have exact left adjoints for the right
order computation. The coefficient functors themselves need not be exact.
The actual derived transformations and maps of limits are used throughout;
no desired component equality or output identification is a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroFamilyConstantCoefficientValues

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance

variable (X : ℤ → C) [∀ q : ℤ, Injective (X q)]

local instance degree_injective (q : ℤ) : Injective ((ZeroFamilyConstantModels.complex X).X q) :=
  SequentialConstantAdjunction.constant_injective (X q)
local instance : (ZeroFamilyConstantModels.complex X).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family X)

@[reassoc]
theorem sourceComplexIso_coefficient (τ : F ⟶ G) :
    ((Functor.whiskerLeft (SequentialDerivedAdjointComparison.limC (C := C)) τ)
        .mapHomologicalComplex (ComplexShape.up ℤ)).app (ZeroFamilyConstantModels.complex X) ≫
        (ZeroFamilyConstantValues.sourceComplexIso (F := G) X).hom =
      (ZeroFamilyConstantValues.sourceComplexIso (F := F) X).hom ≫
        ZeroDifferentialFamily.map (fun q => τ.app (X q)) := by
  ext q
  simp only [HomologicalComplex.comp_f, ZeroFamilyConstantMaps.sourceComplexIso_hom_f,
    ZeroDifferentialFamily.map_f]
  exact (τ.naturality ((SequentialConstantAdjunction.limitIso (X q)).hom)).symm

@[reassoc]
theorem sourceHomologyIso_coefficient (τ : F ⟶ G) (q : ℤ) :
    homologyMap (((Functor.whiskerLeft (SequentialDerivedAdjointComparison.limC (C := C)) τ)
        .mapHomologicalComplex (ComplexShape.up ℤ)).app (ZeroFamilyConstantModels.complex X)) q ≫
        (ZeroFamilyConstantValues.sourceHomologyIso (F := G) X q).hom =
      (ZeroFamilyConstantValues.sourceHomologyIso (F := F) X q).hom ≫ τ.app (X q) := by
  dsimp only [ZeroFamilyConstantValues.sourceHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← homologyMap_comp_assoc, sourceComplexIso_coefficient,
    homologyMap_comp, Category.assoc, ZeroDifferentialFamilyMaps.homology_map]
  simp only [Category.assoc]

/-- The actual left native unit has its original computed source value. -/
@[reassoc]
theorem left_unit_value (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app (ZeroFamilyConstantModels.complex X)) ≫
        (ZeroFamilyConstantValues.leftValueIso (F := F) X q).hom =
      (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).hom.app
          (SequentialDerivedAdjointModels.leftComplex (F := F) (ZeroFamilyConstantModels.complex X)) ≫
        (ZeroFamilyConstantValues.sourceHomologyIso (F := F) X q).hom := by
  haveI := SequentialDerivedAdjointModels.leftUnit_isIso (F := F) (ZeroFamilyConstantModels.complex X)
  dsimp only [ZeroFamilyConstantValues.leftValueIso, SequentialDerivedAdjointModels.leftHomologyIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  rw [← Functor.map_comp_assoc, IsIso.hom_inv_id, Functor.map_id, Category.id_comp]

@[reassoc]
theorem left_coefficient_value (τ : F ⟶ G) (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((UnboundedRightDerivedNatTrans.map τ).app
          ((SequentialDerivedAdjointComparison.RlimC (C := C)).obj
            (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X)))) ≫
        (ZeroFamilyConstantValues.leftValueIso (F := G) X q).hom =
      (ZeroFamilyConstantValues.leftValueIso (F := F) X q).hom ≫ τ.app (X q) := by
  haveI := SequentialDerivedAdjointModels.leftUnit_isIso (F := F) (ZeroFamilyConstantModels.complex X)
  apply (cancel_epi ((SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
    ((SequentialDerivedAdjointComparison.leftUnit (F := F)).app (ZeroFamilyConstantModels.complex X)))).1
  rw [← Functor.map_comp_assoc, DerivedComposedCoefficientMaps.outer_unit_factor,
    Functor.map_comp, Category.assoc, left_unit_value, left_unit_value_assoc]
  rw [(HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality_assoc, sourceHomologyIso_coefficient]
  simp only [Category.assoc]

variable {L L' : D ⥤ C} [L.Additive] [L'.Additive]
  (adjF : L ⊣ F) (adjG : L' ⊣ G)
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits L'] [PreservesFiniteColimits L']

/-- Original naturality of the earned comparison makes the right native
derived coefficient transformation have the same literal component. -/
@[reassoc]
theorem right_coefficient_value (τ : F ⟶ G) (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.RlimD (D := D)).map
          ((UnboundedRightDerivedNatTrans.map
            (SequentialDerivedAdjointCoefficientMaps.systemsMap τ)).app
              (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X)))) ≫
        (ZeroFamilyConstantValues.rightValueIso adjG X q).hom =
      (ZeroFamilyConstantValues.rightValueIso adjF X q).hom ≫ τ.app (X q) := by
  have h := NatTrans.congr_app
    (SequentialDerivedAdjointCoefficientMaps.comparison_coefficient_naturality adjF adjG τ)
    (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X))
  change (SequentialDerivedAdjointComparison.comparison adjF).hom.app
      (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X)) ≫
      (SequentialDerivedAdjointComparison.RlimD (D := D)).map
        ((UnboundedRightDerivedNatTrans.map
          (SequentialDerivedAdjointCoefficientMaps.systemsMap τ)).app
            (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X))) =
    (UnboundedRightDerivedNatTrans.map τ).app
        ((SequentialDerivedAdjointComparison.RlimC (C := C)).obj
          (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X))) ≫
      (SequentialDerivedAdjointComparison.comparison adjG).hom.app
        (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X)) at h
  apply (cancel_epi ((SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
    ((SequentialDerivedAdjointComparison.comparison adjF).hom.app
      (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X))))).1
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc,
    ZeroFamilyConstantValues.comparison_value, ZeroFamilyConstantValues.comparison_value_assoc]
  exact left_coefficient_value X τ q

end CochainComplex.ZeroFamilyConstantCoefficientValues
