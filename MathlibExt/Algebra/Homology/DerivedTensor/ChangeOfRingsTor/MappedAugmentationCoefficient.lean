/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CartanEilenbergModel
public import MathlibExt.Algebra.Homology.CartanEilenberg.SplitCoefficientNaturality

/-!
# Coefficient transformations preserve the actual mapped CE augmentation

A transformation between additive coefficient functors acts on the original resolution
augmentation. The native singleton comparison preserves that transformation. These
squares give the flipped CE augmentation square, and the native totalization symmetry
and singleton-total map give the same square on the total augmentation.

This is the coefficient-functor compatibility needed by change-of-rings Tor. It uses the
existing CE augmentation and total constructor; no output comparison or E₂ square is
assumed, and no new resolution or totalization engine is introduced.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe uD uE vD vE

namespace CategoryTheory.ProjectiveResolution

variable {D : Type uD} {E : Type uE}
  [Category.{vD} D] [Category.{vE} E] [Abelian D] [Abelian E]
  [HasProjectiveResolutions D]
  {U V : D ⥤ E} [U.Additive] [V.Additive]

/-- An actual coefficient transformation preserves the mapped resolution augmentation. -/
@[reassoc]
theorem mappedResolutionAugmentation_coefficient_naturality
    {X : D} (P : ProjectiveResolution X) (τ : U ⟶ V) :
    (NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex ≫
        mappedResolutionAugmentation V P =
      mappedResolutionAugmentation U P ≫ (ChainComplex.single₀ E).map (τ.app X) := by
  have h := (NatTrans.mapHomologicalComplex τ (.down ℕ)).naturality P.π
  simp only [mappedResolutionAugmentation, Category.assoc]
  rw [← Category.assoc, ← h, Category.assoc,
    HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.ProjectiveResolution

namespace HomologicalComplex.CartanEilenbergResolution

variable {D : Type uD} {E : Type uE}
  [Category.{vD} D] [Category.{vE} E] [Abelian D] [Abelian E]
  [HasProjectiveResolutions D]
  {L : ChainComplex D ℕ} (P : CartanEilenbergResolution L)
  {U V : D ⥤ E} [U.Additive] [V.Additive]

/-- The coefficient transformation preserves the actual mapped flipped augmentation. -/
@[reassoc]
theorem mappedFlippedAugmentation_coefficient_naturality (τ : U ⟶ V) :
    (flipFunctor E (.down ℕ) (.down ℕ)).map (mapBicomplexCoefficient P.bicomplex τ) ≫
        P.mappedFlippedAugmentation V =
      P.mappedFlippedAugmentation U ≫
        singleMapBicomplexFunctorDownNat.map
          ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app L) := by
  ext j
  rw [mappedFlippedAugmentation_f, mappedFlippedAugmentation_f]
  exact (P.termResolution j).mappedResolutionAugmentation_coefficient_naturality τ

private theorem coefficient_totalFlipIso_inv_naturality
    {B B' : HomologicalComplex₂ E (.down ℕ) (.down ℕ)} (φ : B ⟶ B') :
    total.map φ (.down ℕ) ≫ (B'.totalFlipIso (.down ℕ)).inv =
      (B.totalFlipIso (.down ℕ)).inv ≫
        total.map ((flipFunctor E (.down ℕ) (.down ℕ)).map φ) (.down ℕ) := by
  ext n
  apply total.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.comp_f, Category.assoc, ιTotal_map_assoc,
    ιTotal_totalFlipIso_f_inv, Linear.units_smul_comp, ιTotal_map,
    Linear.comp_units_smul]

/-- The actual mapped CE total augmentation commutes with every additive coefficient
transformation. Its singleton and totalization maps are the original native ones. -/
@[reassoc]
theorem mappedTotalAugmentation_coefficient_naturality (τ : U ⟶ V) :
    total.map (mapBicomplexCoefficient P.bicomplex τ) (.down ℕ) ≫
        P.mappedTotalAugmentation V =
      P.mappedTotalAugmentation U ≫
        (NatTrans.mapHomologicalComplex τ (.down ℕ)).app L := by
  let m := mapBicomplexCoefficient P.bicomplex τ
  let δ := (NatTrans.mapHomologicalComplex τ (.down ℕ)).app L
  have h := totalAugmentationDownNat_naturality
    ((flipFunctor E (.down ℕ) (.down ℕ)).map m) δ
    (P.mappedFlippedAugmentation U) (P.mappedFlippedAugmentation V)
    (P.mappedFlippedAugmentation_coefficient_naturality τ)
  simp only [mappedTotalAugmentation, Category.assoc]
  rw [← Category.assoc, coefficient_totalFlipIso_inv_naturality, Category.assoc, h]
  simp only [Category.assoc]

end HomologicalComplex.CartanEilenbergResolution
