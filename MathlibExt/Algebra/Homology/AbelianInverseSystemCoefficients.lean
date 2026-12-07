/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AbelianInverseSystemDerivedLimit
public import MathlibExt.Algebra.Homology.NativeCoefficientHomology
public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitNaturality
public import MathlibExt.Algebra.Homology.SequentialHolimTriangles
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Actual coefficient and limit maps in arbitrary abelian systems

Coefficients act on the literal category of inverse systems and its
cochain complexes. Reordering the actual component data gives the original
coefficient tower. The native coefficient morphism of product-difference
triangles identifies each stage map with its original coefficient image.

An exact additive coefficient functor preserving countable products has
native sequential-limit preservation, by the product/equalizer theorem.
The original product/cone coefficient map and canonical localization factors
then give an earned comparison on the actual native Rlim functors. Its
augmentation readout uses precisely the original strict comparison. No
desired coefficient comparison, map equality, or Rlim isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.AbelianInverseSystemCoefficients

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

abbrev systems : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ D) := (Functor.whiskeringRight ℕᵒᵖ C D).obj F
abbrev complexes := (systems F).mapHomologicalComplex (ComplexShape.up ℤ)

/-- This equality reorders the literal component data of mapped system
complexes; it does not assume any window or homology chart. -/
theorem tower_complexes (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    InverseSystemInjectiveModels.tower ((complexes F).obj I) =
      InverseSystemInjectiveModels.tower I ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) := rfl

theorem towerMap_complexes {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (f : I ⟶ J) :
    InverseSystemInjectiveModels.towerMap ((complexes F).map f) =
      Functor.whiskerRight (InverseSystemInjectiveModels.towerMap f)
        (F.mapHomologicalComplex (ComplexShape.up ℤ)) := rfl

/-- The original native triangle morphism fixes the coefficient projection. -/
@[reassoc]
theorem coefficient_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    sequentialHomotopyLimitCoefficientMap F K ≫
        SequentialHolimTriangles.projection (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (SequentialHolimTriangles.projection K) ≫
        piComparison (F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n : ℕ => K.obj (op n)) := by
  simpa only [SequentialHolimTriangles.coefficientMap_hom₁,
    SequentialHolimTriangles.coefficientMap_hom₂] using
      (SequentialHolimTriangles.coefficientMap F K).comm₁.symm

/-- Every actual stage map is the original coefficient image, with the
native product comparison and its exact original coordinate. -/
@[reassoc]
theorem coefficient_stage (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℕ) :
    sequentialHomotopyLimitCoefficientMap F K ≫
        SequentialHolimTriangles.stage (K ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) n =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (SequentialHolimTriangles.stage K n) := by
  rw [SequentialHolimTriangles.stage, ← Category.assoc, coefficient_projection,
    Category.assoc, piComparison_comp_π, ← Functor.map_comp] <;> rfl

abbrev holimMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)) ⟶
      sequentialHomotopyLimit (InverseSystemInjectiveModels.tower ((complexes F).obj I)) :=
  sequentialHomotopyLimitCoefficientMap F (InverseSystemInjectiveModels.tower I)

section ExactPreservation

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : PreservesLimitsOfShape ℕᵒᵖ F := AbelianCountable.preservesSequentialLimits F

/-- Native equalizer and countable-product preservation earn the original
ordinary inverse-limit comparison, including its actual limit.post map. -/
def limitIso : lim (J := ℕᵒᵖ) (C := C) ⋙ F ≅ systems F ⋙ lim (J := ℕᵒᵖ) (C := D) :=
  preservesLimitNatIso F

@[simp]
theorem limitIso_hom_app (A : ℕᵒᵖ ⥤ C) : (limitIso F).hom.app A = limit.post A F := rfl

/-- Native product preservation earns this isomorphism of actual cone maps. -/
def holimIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)) ≅
      sequentialHomotopyLimit (InverseSystemInjectiveModels.tower ((complexes F).obj I)) :=
  sequentialHomotopyLimitCoefficientIso F (InverseSystemInjectiveModels.tower I)

@[simp]
theorem holimIso_hom (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : (holimIso F I).hom = holimMap F I :=
  sequentialHomotopyLimitCoefficientIso_hom F (InverseSystemInjectiveModels.tower I)

def homologyIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) :
    F.obj ((sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)).homology q) ≅
      (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower ((complexes F).obj I))).homology q :=
  NativeCoefficientHomology.iso F (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)) q ≪≫
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) q).mapIso (holimIso F I)

@[reassoc]
theorem homologyIso_stage (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) (n : ℕ) :
    (homologyIso F I q).hom ≫ homologyMap
        (SequentialHolimTriangles.stage (InverseSystemInjectiveModels.tower ((complexes F).obj I)) n) q =
      F.map (homologyMap (SequentialHolimTriangles.stage (InverseSystemInjectiveModels.tower I) n) q) ≫
        (NativeCoefficientHomology.iso F ((InverseSystemInjectiveModels.tower I).obj (op n)) q).hom := by
  dsimp only [homologyIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [holimIso_hom, Category.assoc, ← homologyMap_comp, coefficient_stage]
  exact (NativeCoefficientHomology.iso_hom_naturality F
    (SequentialHolimTriangles.stage (InverseSystemInjectiveModels.tower I) n) q).symm

section Derived

variable [EnoughInjectives C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  [EnoughInjectives D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]

/-- The actual coefficient map on native Rlim uses the original
realizations, native localization factor and actual product/cone map. -/
def derivedMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    F.mapDerivedCategory.obj
        ((AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).obj (DerivedCategory.Q.obj I)) ⟶
      (AbelianInverseSystemDerivedLimit.derivedLimit (C := D)).obj
        (DerivedCategory.Q.obj ((complexes F).obj I)) :=
  F.mapDerivedCategory.map (AbelianInverseSystemDerivedLimit.realization I).hom ≫
    F.mapDerivedCategoryFactors.hom.app (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)) ≫
    DerivedCategory.Q.map (holimMap F I) ≫
    (AbelianInverseSystemDerivedLimit.realization ((complexes F).obj I)).inv

instance derivedMap_isIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : IsIso (derivedMap F I) := by
  haveI : IsIso (holimMap F I) := by rw [← holimIso_hom]; infer_instance
  dsimp only [derivedMap]
  infer_instance

def derivedIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) := asIso (derivedMap F I)

@[reassoc]
theorem derivedMap_naturality {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (f : I ⟶ J) :
    F.mapDerivedCategory.map
        ((AbelianInverseSystemDerivedLimit.derivedLimit (C := C)).map (DerivedCategory.Q.map f)) ≫
        derivedMap F J =
      derivedMap F I ≫ (AbelianInverseSystemDerivedLimit.derivedLimit (C := D)).map
        (DerivedCategory.Q.map ((complexes F).map f)) := by
  dsimp only [derivedMap]
  rw [← Category.assoc, ← F.mapDerivedCategory.map_comp,
    AbelianInverseSystemDerivedLimit.realization_naturality,
    F.mapDerivedCategory.map_comp, Category.assoc]
  rw [F.mapDerivedCategoryFactors_hom_naturality_assoc]
  rw [Category.assoc, ← Functor.map_comp_assoc,
    sequentialHomotopyLimitCoefficientMap_naturality, Functor.map_comp, Category.assoc]
  rw [← towerMap_complexes F f]
  rw [(AbelianInverseSystemDerivedLimit.realizationNatIso (C := D)).inv.naturality
    ((complexes F).map f)] <;> simp only [Category.assoc]

/-- The earned component comparisons and the original native naturality
give an actual coefficient-natural comparison on system complexes. -/
def derivedNatIso :
    (DerivedCategory.Q ⋙ AbelianInverseSystemDerivedLimit.derivedLimit (C := C)) ⋙
        F.mapDerivedCategory ≅
      complexes F ⋙ DerivedCategory.Q ⋙ AbelianInverseSystemDerivedLimit.derivedLimit (C := D) :=
  NatIso.ofComponents (derivedIso F) (derivedMap_naturality F)

/-- The original native unit has the original strict-augmentation value
under coefficient transport, without a supplied desired unit square. -/
@[reassoc]
theorem unit_derivedMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    F.mapDerivedCategory.map (AbelianInverseSystemDerivedLimit.unit I) ≫
        derivedMap F I ≫ (AbelianInverseSystemDerivedLimit.realization ((complexes F).obj I)).hom =
      F.mapDerivedCategoryFactors.hom.app (InverseSystemInjectiveModels.strict I) ≫
        DerivedCategory.Q.map
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (InverseSystemInjectiveModels.comparison I) ≫
            holimMap F I) := by
  dsimp only [derivedMap]
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, ← F.mapDerivedCategory.map_comp, AbelianInverseSystemDerivedLimit.unit_realization,
    Category.assoc, F.mapDerivedCategoryFactors_hom_naturality, Category.assoc, ← Functor.map_comp]

end Derived

end ExactPreservation

end CochainComplex.AbelianInverseSystemCoefficients
