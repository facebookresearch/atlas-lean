/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialDerivedAdjointModels

/-!
# Original maps under the native composed-unit homology computations

On two actual system K-injective complexes the original native composed
units are invertible. Their original naturality, followed by the canonical
native homology factors, fixes the homology value of every actual model
map. The formula applies to both orders of the right-adjoint coefficient
and inverse-limit comparison. It does not choose a derived map or assume
a homology naturality square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.SequentialDerivedModelHomologyMaps

universe uC vC uD vD uE vE

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]

/-- Only inverse naturality of the actual unit is used; this internal
lemma does not construct models or a replacement comparison. -/
private theorem inverse_unit_map {E : Type uE} [Category.{vE} E]
    {A : E ⥤ CochainComplex D ℤ} {B : E ⥤ DerivedCategory D}
    (η : A ⋙ DerivedCategory.Q ⟶ B) {I J : E}
    [IsIso (η.app I)] [IsIso (η.app J)] (f : I ⟶ J) :
    B.map f ≫ inv (η.app J) = inv (η.app I) ≫ DerivedCategory.Q.map (A.map f) := by
  apply (cancel_epi (η.app I)).1
  rw [← Category.assoc, ← η.naturality f, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} [I.IsKInjective] [J.IsKInjective]

@[reassoc]
theorem leftHomologyIso_naturality (f : I ⟶ J) (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.RlimC (C := C) ⋙
          SequentialDerivedAdjointComparison.RF (F := F)).map (DerivedCategory.Q.map f)) ≫
        (SequentialDerivedAdjointModels.leftHomologyIso (F := F) J q).hom =
      (SequentialDerivedAdjointModels.leftHomologyIso (F := F) I q).hom ≫
        homologyMap (((SequentialDerivedAdjointComparison.limC (C := C) ⋙ F)
          .mapHomologicalComplex (ComplexShape.up ℤ)).map f) q := by
  haveI := SequentialDerivedAdjointModels.leftUnit_isIso (F := F) I
  haveI := SequentialDerivedAdjointModels.leftUnit_isIso (F := F) J
  dsimp only [SequentialDerivedAdjointModels.leftHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  rw [← Functor.map_comp_assoc, inverse_unit_map
    (SequentialDerivedAdjointComparison.leftUnit (F := F)) f, Functor.map_comp,
    Category.assoc, (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
      (ComplexShape.up ℤ) q).hom.naturality]
  simp only [Category.assoc]

@[reassoc]
theorem rightHomologyIso_naturality (f : I ⟶ J) (q : ℤ) :
    (SequentialDerivedAdjointModels.homologyFunctor (D := D) q).map
        ((SequentialDerivedAdjointComparison.RsysF (F := F) ⋙
          SequentialDerivedAdjointComparison.RlimD (D := D)).map (DerivedCategory.Q.map f)) ≫
        (SequentialDerivedAdjointModels.rightHomologyIso adj J q).hom =
      (SequentialDerivedAdjointModels.rightHomologyIso adj I q).hom ≫
        homologyMap (((SequentialDerivedAdjointComparison.sysF (F := F) ⋙
          SequentialDerivedAdjointComparison.limD (D := D))
          .mapHomologicalComplex (ComplexShape.up ℤ)).map f) q := by
  haveI := SequentialDerivedAdjointModels.rightUnit_isIso adj I
  haveI := SequentialDerivedAdjointModels.rightUnit_isIso adj J
  dsimp only [SequentialDerivedAdjointModels.rightHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_inv, asIso_inv]
  rw [← Functor.map_comp_assoc, inverse_unit_map
    (SequentialDerivedAdjointComparison.rightUnit (F := F)) f, Functor.map_comp,
    Category.assoc, (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
      (ComplexShape.up ℤ) q).hom.naturality]
  simp only [Category.assoc]

end CochainComplex.SequentialDerivedModelHomologyMaps
