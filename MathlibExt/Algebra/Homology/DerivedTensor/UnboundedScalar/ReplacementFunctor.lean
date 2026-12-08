/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.SourceModels

/-!
# Functorial lifts from actual unbounded source models

A family of genuine K-projective/QI source models determines a homotopy-valued replacement
functor. Native derived-Hom bijectivity lifts the actual input map and forces identity and
composition laws. No functorial choice of cochain maps or desired coherence law is an input.

This is conditional on actual objectwise source models, not a proof of their existence for
all unbounded module complexes. That existence prerequisite remains open. Source K-projective
homotopy morphisms reflect derived isomorphisms, so the lifted replacement functor inverts
actual QIs before any scalar extension; the latter needs no exactness or flatness assumption.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Actual objectwise arbitrary-unbounded source replacement data; existence is not asserted here. -/
abbrev SourceModelFamily := ∀ X : CochainComplex (ModuleCat.{u} R) ℤ, SourceModel X

/-- Native derived lifts make actual objectwise source data functorial in the homotopy category. -/
def sourceReplacementFunctor (P : SourceModelFamily (R := R)) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ HomotopyCategory (ModuleCat.{u} R) (.up ℤ) where
  obj X := (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj (P X).complex
  map f := (P _).derivedLift (P _) (DerivedCategory.Q.map f)
  map_id X := by rw [Functor.map_id, SourceModel.derivedLift_id]
  map_comp f g := by rw [Functor.map_comp, SourceModel.derivedLift_comp]

/-- The source replacement lift has its actual derived input-map readback. -/
theorem sourceReplacementFunctor_map_readback (P : SourceModelFamily (R := R))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) :
    DerivedCategory.Qh.map ((sourceReplacementFunctor P).map f) =
      (P X).derivedAugmentationIso.hom ≫ DerivedCategory.Q.map f ≫ (P Y).derivedAugmentationIso.inv :=
  (P X).derivedLift_readback (P Y) (DerivedCategory.Q.map f)

/-- A homotopy morphism between actual K-projective sources is an isomorphism if its
actual derived image is; the inverse is earned by native derived-Hom surjectivity. -/
theorem sourceKProjective_isIso_of_Qh_map_isIso
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsKProjective] [L.IsKProjective]
    (f : (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj L)
    [IsIso (DerivedCategory.Qh.map f)] : IsIso f := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective L _).surjective
    (inv (DerivedCategory.Qh.map f))
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (CochainComplex.IsKProjective.Qh_map_bijective K _).injective
    rw [Functor.map_comp, hg, IsIso.hom_inv_id, Functor.map_id]
  · apply (CochainComplex.IsKProjective.Qh_map_bijective L _).injective
    rw [Functor.map_comp, hg, IsIso.inv_hom_id, Functor.map_id]

/-- Every actual input QI is inverted by the source replacement functor, before scalar extension. -/
theorem sourceReplacementFunctor_map_isIso (P : SourceModelFamily (R := R))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) [QuasiIso f] :
    IsIso ((sourceReplacementFunctor P).map f) := by
  have hD : IsIso (DerivedCategory.Qh.map ((sourceReplacementFunctor P).map f)) := by
    rw [sourceReplacementFunctor_map_readback]
    infer_instance
  letI := hD
  exact sourceKProjective_isIso_of_Qh_map_isIso (P X).complex (P Y).complex _

/-- The actual source augmentations form a natural isomorphism after native derived localization. -/
def sourceReplacementDerivedAugmentationIso (P : SourceModelFamily (R := R)) :
    sourceReplacementFunctor P ⋙ DerivedCategory.Qh ≅ DerivedCategory.Q :=
  NatIso.ofComponents (fun X => (P X).derivedAugmentationIso)
    (fun {X Y} f => by
      rw [sourceReplacementFunctor_map_readback]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Different actual source families compare by the native lift of the identity derived input map. -/
def sourceReplacementComparison (P Q : SourceModelFamily (R := R)) :
    sourceReplacementFunctor P ⟶ sourceReplacementFunctor Q where
  app X := (P X).derivedLift (Q X) (𝟙 (DerivedCategory.Q.obj X))
  naturality {X Y} f := by
    change (P X).derivedLift (P Y) (DerivedCategory.Q.map f) ≫
      (P Y).derivedLift (Q Y) (𝟙 _) =
      (P X).derivedLift (Q X) (𝟙 _) ≫ (Q X).derivedLift (Q Y) (DerivedCategory.Q.map f)
    rw [← SourceModel.derivedLift_comp, ← SourceModel.derivedLift_comp,
      Category.comp_id, Category.id_comp]

/-- The actual comparison of source families is an isomorphism, earned from its derived identity. -/
def sourceReplacementComparisonIso (P Q : SourceModelFamily (R := R)) :
    sourceReplacementFunctor P ≅ sourceReplacementFunctor Q := by
  have h (X : CochainComplex (ModuleCat.{u} R) ℤ) : IsIso ((sourceReplacementComparison P Q).app X) := by
    apply sourceKProjective_isIso_of_Qh_map_isIso (P X).complex (Q X).complex
    rw [SourceModel.derivedLift_readback]
    dsimp only [SourceModel.derivedComparison]
    infer_instance
  letI : ∀ X, IsIso ((sourceReplacementComparison P Q).app X) := h
  exact asIso (sourceReplacementComparison P Q)

/-- Native comparison lifts satisfy the source-family transitivity law without an assumed coherence input. -/
theorem sourceReplacementComparison_comp (P Q T : SourceModelFamily (R := R)) :
    sourceReplacementComparison P Q ≫ sourceReplacementComparison Q T =
      sourceReplacementComparison P T := by
  apply NatTrans.ext
  funext X
  change (P X).derivedLift (Q X) (𝟙 _) ≫ (Q X).derivedLift (T X) (𝟙 _) =
    (P X).derivedLift (T X) (𝟙 _)
  rw [← SourceModel.derivedLift_comp, Category.id_comp]

end ModuleCat.DerivedTensor.UnboundedScalar
