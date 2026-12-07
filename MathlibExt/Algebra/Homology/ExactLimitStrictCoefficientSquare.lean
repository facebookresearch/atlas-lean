/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AbelianInverseSystemCoefficients
public import MathlibExt.Algebra.Homology.InverseSystemDerivedCoefficients
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedComposition

/-!
# The actual strict coefficient-limit map and original holim unit square

The native limit.post map in each system degree is the original ordinary
coefficient-limit transformation. Native limit projections compare this
degreewise strict map with the limit.post map on the actual cochain tower.
The existing shifted-cone coefficient square then gives the original
strict-limit-to-holim augmentation square on the system complex itself.

Only additivity is used for these literal maps. Exactness and exact
countable products enter later when these original maps are localized and
their native unbounded units are computed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ExactLimitStrictCoefficientSquare

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits

abbrev ordinary := InverseSystemDerivedCoefficients.limitComparison F

/-- The map is the actual prolongation of the original ordinary
coefficient-limit transformation, with its native degree components. -/
def strictMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (InverseSystemInjectiveModels.strict I) ⟶
      InverseSystemInjectiveModels.strict ((AbelianInverseSystemCoefficients.complexes F).obj I) :=
  (UnboundedRightDerivedComposition.cochainComposition
      (lim (J := ℕᵒᵖ) (C := C)) F).hom.app I ≫
    ((ordinary F).mapHomologicalComplex (ComplexShape.up ℤ)).app I ≫
    (UnboundedRightDerivedComposition.cochainComposition
      (AbelianInverseSystemCoefficients.systems F) (lim (J := ℕᵒᵖ) (C := D))).inv.app I

@[simp]
theorem strictMap_f (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) :
    (strictMap F I).f q = limit.post (I.X q) F := by
  change (𝟙 _ ≫ limit.post (I.X q) F) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Actual evaluation and limit projections identify the original two
ways of applying the strict coefficient map. -/
@[reassoc]
theorem strictIso_coefficient (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    limit.post (InverseSystemInjectiveModels.tower I) (F.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        (InverseSystemInjectiveModels.strictIso
          ((AbelianInverseSystemCoefficients.complexes F).obj I)).hom =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (InverseSystemInjectiveModels.strictIso I).hom ≫
        strictMap F I := by
  ext q
  apply limit.hom_ext
  intro n
  change (limit.post (InverseSystemInjectiveModels.tower I)
      (F.mapHomologicalComplex (ComplexShape.up ℤ))).f q ≫
      (InverseSystemInjectiveModels.strictIso
        ((AbelianInverseSystemCoefficients.complexes F).obj I)).hom.f q ≫
        limit.π (((AbelianInverseSystemCoefficients.complexes F).obj I).X q) n =
    F.map ((InverseSystemInjectiveModels.strictIso I).hom.f q) ≫
      (strictMap F I).f q ≫ limit.π (((AbelianInverseSystemCoefficients.complexes F).obj I).X q) n
  rw [InverseSystemInjectiveModels.strictIso_hom_projection,
    strictMap_f, limit.post_π, ← F.map_comp,
    InverseSystemInjectiveModels.strictIso_hom_projection]
  have hp := congrArg (fun f => f.f q)
    (limit.post_π (InverseSystemInjectiveModels.tower I)
      (F.mapHomologicalComplex (ComplexShape.up ℤ)) n)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hp
  exact hp

@[reassoc]
theorem strictIso_inv_coefficient (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (InverseSystemInjectiveModels.strictIso I).inv ≫
        limit.post (InverseSystemInjectiveModels.tower I) (F.mapHomologicalComplex (ComplexShape.up ℤ)) =
      strictMap F I ≫ (InverseSystemInjectiveModels.strictIso
        ((AbelianInverseSystemCoefficients.complexes F).obj I)).inv := by
  apply (cancel_mono (InverseSystemInjectiveModels.strictIso
    ((AbelianInverseSystemCoefficients.complexes F).obj I)).hom).1
  simp only [Category.assoc]
  rw [strictIso_coefficient, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual original augmentation square holds on the original
system complex, with its original degreewise limit.post map. -/
@[reassoc]
theorem comparison_coefficient (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (InverseSystemInjectiveModels.comparison I) ≫
        AbelianInverseSystemCoefficients.holimMap F I =
      strictMap F I ≫ InverseSystemInjectiveModels.comparison
        ((AbelianInverseSystemCoefficients.complexes F).obj I) := by
  rw [InverseSystemInjectiveModels.comparison, Functor.map_comp, Category.assoc,
    SequentialStrictHolimComparison.coefficient_naturality, ← Category.assoc,
    strictIso_inv_coefficient]
  simp only [InverseSystemInjectiveModels.comparison, Category.assoc]

end CochainComplex.ExactLimitStrictCoefficientSquare
