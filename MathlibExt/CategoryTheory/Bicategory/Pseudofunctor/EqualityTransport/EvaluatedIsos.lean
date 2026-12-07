/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndpointTransport
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrictTargetBicategory
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.WhiskeringWholeComparison
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Coherence

/-! # Whole chosen Iso evaluation under full endpoint transport and actual interchangers -/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uX vX wX uY vY wY uZ vZ wZ

variable {X : Type uX} [Bicategory.{wX, vX} X]
  {Y : Type uY} [Bicategory.{wY, vY} Y]
  {Z : Type uZ} [Bicategory.{wZ, vZ} Z]

/-- Evaluation preserves the entire given equality modification and both original receivers. -/
theorem isEqualityTransport_modIsoApp {F G : X ⥤ᵖ Y}
    {η υ : F ⟶ G} (I : η ≅ υ) (x : X) (hI : IsEqualityTransport I) :
    IsEqualityTransport (modIsoApp I x) := by
  simpa only [StrongTrans.appFunctor_obj, StrongTrans.appFunctor_mapIso] using
    isEqualityTransport_mapIso (StrongTrans.appFunctor F G x) hI

/-- Full endpoint transport retains the entire selected evaluated equality Iso. -/
theorem isEqualityTransport_modIsoApp_transport
    {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ υ₀ : F₀ ⟶ G₀} {η₁ υ₁ : F₁ ⟶ G₁}
    (hη : HEq η₀ η₁) (hυ : HEq υ₀ υ₁) (I : η₁ ≅ υ₁) (a : X)
    (hI : IsEqualityTransport (modIsoApp I a)) :
    IsEqualityTransport
      (modIsoApp (StrongTrans.transportIsoEndpoints hF hG hη hυ I) a) := by
  cases hF
  cases hG
  cases eq_of_heq hη
  cases eq_of_heq hυ
  exact hI

/-- The actual whole evaluated interchanger is the given structural transformation's square. -/
theorem isEqualityTransport_modIsoApp_interchanger
    {F F' : X ⥤ᵖ Y} {G G' : Y ⥤ᵖ Z} (η : F ⟶ F') (θ : G ⟶ G') (a : X)
    (hNat : IsEqualityTransport (θ.naturality (η.app a))) :
    IsEqualityTransport (modIsoApp (interchanger η θ) a) := by
  have h : modIsoApp (interchanger η θ) a = θ.naturality (η.app a) := Iso.ext rfl
  rw [h]
  exact hNat

/-- Equality of every whole original evaluated Iso reflects its full modification Iso. -/
theorem isEqualityTransport_of_modIsoApp {F G : X ⥤ᵖ Y} {η υ : F ⟶ G} (I : η ≅ υ)
    (hI : ∀ a, IsEqualityTransport (modIsoApp I a)) : IsEqualityTransport I := by
  let hApp := fun a => Classical.choose (hI a)
  apply StrongTrans.iso_eqToIso_of_components I hApp
  intro a
  exact congrArg Iso.hom (Classical.choose_spec (hI a))

/-- Complete endpoint transport preserves the same whole modification equality Iso. -/
theorem isEqualityTransport_transportIsoEndpoints
    {F₀ F₁ G₀ G₁ : X ⥤ᵖ Y} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η₀ υ₀ : F₀ ⟶ G₀} {η₁ υ₁ : F₁ ⟶ G₁}
    (hη : HEq η₀ η₁) (hυ : HEq υ₀ υ₁) (I : η₁ ≅ υ₁) (hI : IsEqualityTransport I) :
    IsEqualityTransport (StrongTrans.transportIsoEndpoints hF hG hη hυ I) := by
  cases hF
  cases hG
  cases eq_of_heq hη
  cases eq_of_heq hυ
  exact hI

/-- The entire prewhiskered Iso retains the original complete equality witness. -/
theorem isEqualityTransport_pfWhiskerLeftIso (P : X ⥤ᵖ Y)
    {F G : Y ⥤ᵖ Z} {η υ : F ⟶ G} (I : η ≅ υ) (hI : IsEqualityTransport I) :
    IsEqualityTransport (pfWhiskerLeftIso P I) := by
  rcases hI with ⟨p, rfl⟩
  cases p
  refine ⟨rfl, ?_⟩
  apply Iso.ext
  rfl

/-- The entire postwhiskered Iso keeps the actual full local map, including its identity law. -/
theorem isEqualityTransport_pfWhiskerRightIso (P : Y ⥤ᵖ Z)
    {F G : X ⥤ᵖ Y} {η υ : F ⟶ G} (I : η ≅ υ) (hI : IsEqualityTransport I) :
    IsEqualityTransport (pfWhiskerRightIso P I) := by
  rcases hI with ⟨p, rfl⟩
  cases p
  refine ⟨rfl, ?_⟩
  apply Iso.ext
  apply StrongTrans.homCategory.ext
  intro a
  change P.map₂ (𝟙 (η.app a)) = 𝟙 (P.map (η.app a))
  exact P.map₂_id (η.app a)

/-- The original complete post-composition comparison keeps all supplied mapComp Isos. -/
theorem isEqualityTransport_pfWhiskerRightVcomp (P : Y ⥤ᵖ Z)
    {F G H : X ⥤ᵖ Y} (η : F ⟶ G) (υ : G ⟶ H)
    (hComp : ∀ a, IsEqualityTransport (P.mapComp (η.app a) (υ.app a))) :
    IsEqualityTransport (pfWhiskerRightVcomp η υ P) := by
  apply isEqualityTransport_of_modIsoApp
  intro a
  have h : modIsoApp (pfWhiskerRightVcomp η υ P) a = P.mapComp (η.app a) (υ.app a) :=
    Iso.ext rfl
  rw [h]
  exact hComp a

end CategoryTheory
