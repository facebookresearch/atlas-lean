/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroFamilyConstantMaps
public import MathlibExt.Algebra.Homology.SequentialDerivedModelHomologyMaps

/-!
# Literal family-map values in both derived constant-limit orders

The original ordinary coefficient-limit source chart has the literal
degree-map value. Native composed-unit homology naturality then proves the
same formula on the left derived order. Original naturality of the earned
coefficient-limit comparison gives it on the right order.

Both homology maps are the native derived maps of the actual original
constant-system cochain morphism. No equality of those maps or output
homology identification is supplied as a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroFamilyConstantValueMaps

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance

variable {X Y : ℤ → C} [∀ q : ℤ, Injective (X q)] [∀ q : ℤ, Injective (Y q)]

local instance degree_injective_X (q : ℤ) : Injective ((ZeroFamilyConstantModels.complex X).X q) :=
  SequentialConstantAdjunction.constant_injective (X q)
local instance degree_injective_Y (q : ℤ) : Injective ((ZeroFamilyConstantModels.complex Y).X q) :=
  SequentialConstantAdjunction.constant_injective (Y q)
local instance : (ZeroFamilyConstantModels.complex X).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family X)
local instance : (ZeroFamilyConstantModels.complex Y).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family Y)

@[reassoc]
theorem sourceHomologyIso_naturality (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    homologyMap (((SequentialDerivedAdjointComparison.limC (C := C) ⋙ F)
        .mapHomologicalComplex (ComplexShape.up ℤ)).map (ZeroFamilyConstantMaps.map f)) q ≫
        (ZeroFamilyConstantValues.sourceHomologyIso (F := F) Y q).hom =
      (ZeroFamilyConstantValues.sourceHomologyIso (F := F) X q).hom ≫ F.map (f q) := by
  dsimp only [ZeroFamilyConstantValues.sourceHomologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← homologyMap_comp_assoc, ZeroFamilyConstantMaps.sourceComplexIso_naturality,
    homologyMap_comp, Category.assoc, ZeroDifferentialFamilyMaps.homology_map]
  simp only [Category.assoc]

@[reassoc]
theorem leftValueIso_naturality (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.RlimC (C := C) ⋙
          SequentialDerivedAdjointComparison.RF (F := F)).map
            (DerivedCategory.Q.map (ZeroFamilyConstantMaps.map f))) ≫
        (ZeroFamilyConstantValues.leftValueIso (F := F) Y q).hom =
      (ZeroFamilyConstantValues.leftValueIso (F := F) X q).hom ≫ F.map (f q) := by
  dsimp only [ZeroFamilyConstantValues.leftValueIso, Iso.trans_hom]
  rw [← Category.assoc, SequentialDerivedModelHomologyMaps.leftHomologyIso_naturality,
    Category.assoc, sourceHomologyIso_naturality]
  simp only [Category.assoc]

@[reassoc]
theorem rightValueIso_naturality (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.RsysF (F := F) ⋙
          SequentialDerivedAdjointComparison.RlimD (D := D)).map
            (DerivedCategory.Q.map (ZeroFamilyConstantMaps.map f))) ≫
        (ZeroFamilyConstantValues.rightValueIso adj Y q).hom =
      (ZeroFamilyConstantValues.rightValueIso adj X q).hom ≫ F.map (f q) := by
  apply (cancel_epi ((SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
    ((SequentialDerivedAdjointComparison.comparison adj).hom.app
      (DerivedCategory.Q.obj (ZeroFamilyConstantModels.complex X))))).1
  rw [← Functor.map_comp_assoc, ← (SequentialDerivedAdjointComparison.comparison adj).hom.naturality,
    Functor.map_comp, Category.assoc, ZeroFamilyConstantValues.comparison_value,
    ZeroFamilyConstantValues.comparison_value_assoc]
  exact leftValueIso_naturality f q

end CochainComplex.ZeroFamilyConstantValueMaps
