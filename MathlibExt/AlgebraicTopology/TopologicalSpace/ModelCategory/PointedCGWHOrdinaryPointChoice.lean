/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHOrdinaryPointAdequacy
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHFibrantReplacement
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementComparisonInverse
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedDerivedPointFunctor

/-!
# Replacement-choice invariance of ordinary points of the pointed CGWH derived self-enrichment

Two pairs of replacements of `PointedCGWH = Under CGWH.point` are compared: the actual pair
(the actual cofibrant replacement with the identity fibrant replacement) and the iterated/horn
pair (the two-fold cofibrant replacement with the horn small-object fibrant replacement). Both give
derived self-enrichments of the pointed homotopy category over the derived smash product, related
by the replacement-choice enriched functor and its inverse.

The bijection between ordinary morphisms and points of the derived self-enriched Hom for the
actual pair, `ordinaryPointEquiv`, followed by the enriched comparison, is the ordinary point map
of the iterated/horn pair; that map is therefore bijective too. The inverse comparison carries the
iterated/horn points back to the actual ones, so the round trip through both enrichments is the
identity. On an original pointed map both points are the projected curry followed by the map
from the original based mapping object of the corresponding pair.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization ChosenDerivedEnrichedComposition
open EnrichedReplacementChoiceIso EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

attribute [local instance] derivedSmashMonoidal derivedProjectionLaxMonoidal

/-- The two-fold cofibrant replacement. -/
abbrev iteratedCofibrantReplacement : CofibrantReplacementData (C := PointedCGWH.{u, v}) :=
  commonQC cofibrantReplacement cofibrantReplacement

/-- The enriched comparison from the actual pair to the iterated/horn pair. -/
abbrev hornChoiceFunctor :
    @EnrichedFunctor (Ho) _ _ (Ho)
      (enrichment cofibrantReplacement.{u, v} fibrantReplacement selfHomClassCompatibility) (Ho)
      (enrichment iteratedCofibrantReplacement hornFibrantReplacement
        selfHomClassCompatibility) :=
  replacementChoiceFunctor _ _ _ _ _

/-- The inverse enriched comparison from the iterated/horn pair to the actual pair. -/
abbrev hornChoiceInverse :
    @EnrichedFunctor (Ho) _ _ (Ho)
      (enrichment iteratedCofibrantReplacement.{u, v} hornFibrantReplacement
        selfHomClassCompatibility) (Ho)
      (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) :=
  replacementChoiceFunctor _ _ _ _ _

/-- The enriched comparison on the derived self-enriched Hom from `X` to `Y`. -/
abbrev hornChoiceMap (X Y : Ho) :
    ((derived (V := PointedCGWH.{u, v}) cofibrantReplacement fibrantReplacement
      selfHomClassCompatibility).obj (op X)).obj Y ⟶
    ((derived (V := PointedCGWH.{u, v}) iteratedCofibrantReplacement hornFibrantReplacement
      selfHomClassCompatibility).obj (op X)).obj Y :=
  @EnrichedFunctor.map (Ho) _ _ (Ho)
    (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility) (Ho)
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    hornChoiceFunctor X Y

/-- The inverse enriched comparison on the derived self-enriched Hom from `X` to `Y`. -/
abbrev hornChoiceInverseMap (X Y : Ho) :
    ((derived (V := PointedCGWH.{u, v}) iteratedCofibrantReplacement hornFibrantReplacement
      selfHomClassCompatibility).obj (op X)).obj Y ⟶
    ((derived (V := PointedCGWH.{u, v}) cofibrantReplacement fibrantReplacement
      selfHomClassCompatibility).obj (op X)).obj Y :=
  @EnrichedFunctor.map (Ho) _ _ (Ho)
    (enrichment iteratedCofibrantReplacement hornFibrantReplacement selfHomClassCompatibility)
    (Ho) (enrichment cofibrantReplacement fibrantReplacement selfHomClassCompatibility)
    hornChoiceInverse X Y

/-- Ordinary morphisms of the pointed homotopy category are the points of the derived
self-enriched Hom of the actual pair. -/
def ordinaryPointEquiv (X Y : Ho) :
    (X ⟶ Y) ≃ (𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{u, v}) cofibrantReplacement
      fibrantReplacement selfHomClassCompatibility).obj (op X)).obj Y) :=
  Equiv.ofBijective _ (ordinaryPoint_bijective X Y)

theorem ordinaryPointEquiv_apply {X Y : Ho} (f : X ⟶ Y) :
    ordinaryPointEquiv X Y f =
      ordinaryPoint cofibrantReplacement.{u, v} fibrantReplacement selfHomClassCompatibility f :=
  rfl

/-- The iterated/horn point bijection: the actual one followed by the enriched comparison. -/
def hornOrdinaryPointEquiv (X Y : Ho) :
    (X ⟶ Y) ≃ (𝟙_ (Ho) ⟶ ((derived (V := PointedCGWH.{u, v}) iteratedCofibrantReplacement
      hornFibrantReplacement selfHomClassCompatibility).obj (op X)).obj Y) :=
  (ordinaryPointEquiv X Y).trans
    (((derivedChoiceIso cofibrantReplacement iteratedCofibrantReplacement fibrantReplacement
      hornFibrantReplacement selfHomClassCompatibility).app (op X)).app Y).homToEquiv

/-- The actual points followed by the enriched comparison are the iterated/horn points. -/
theorem ordinaryPointEquiv_comp_choice {X Y : Ho} (f : X ⟶ Y) :
    ordinaryPointEquiv X Y f ≫ hornChoiceMap.{u, v} X Y = hornOrdinaryPointEquiv X Y f :=
  rfl

/-- The iterated/horn point bijection is the ordinary point map of the iterated/horn pair. -/
theorem hornOrdinaryPointEquiv_apply {X Y : Ho} (f : X ⟶ Y) :
    hornOrdinaryPointEquiv X Y f =
      ordinaryPoint iteratedCofibrantReplacement.{u, v} hornFibrantReplacement
        selfHomClassCompatibility f :=
  ordinaryPoint_choice _ _ _ _ _ f

/-- Hence every ordinary point map of the iterated/horn derived self-enrichment is bijective. -/
theorem hornOrdinaryPoint_bijective (X Y : Ho) :
    Function.Bijective (ordinaryPoint iteratedCofibrantReplacement.{u, v} hornFibrantReplacement
      selfHomClassCompatibility (X := X) (Y := Y)) := by
  have : ordinaryPoint iteratedCofibrantReplacement.{u, v} hornFibrantReplacement
      selfHomClassCompatibility (X := X) (Y := Y) = hornOrdinaryPointEquiv X Y :=
    funext fun f ↦ (hornOrdinaryPointEquiv_apply f).symm
  rw [this]
  exact (hornOrdinaryPointEquiv X Y).bijective

/-- The inverse enriched comparison carries the iterated/horn points to the actual points. -/
theorem hornOrdinaryPointEquiv_comp_inverse {X Y : Ho} (f : X ⟶ Y) :
    hornOrdinaryPointEquiv X Y f ≫ hornChoiceInverseMap.{u, v} X Y = ordinaryPointEquiv X Y f := by
  rw [hornOrdinaryPointEquiv_apply, ordinaryPointEquiv_apply]
  exact ordinaryPoint_choice _ _ _ _ _ f

/-- The round trip of an actual point through the enriched comparison and its inverse. -/
theorem ordinaryPointEquiv_roundTrip {X Y : Ho} (f : X ⟶ Y) :
    ordinaryPointEquiv X Y f ≫ hornChoiceMap.{u, v} X Y ≫ hornChoiceInverseMap.{u, v} X Y =
      ordinaryPointEquiv X Y f := by
  rw [← Category.assoc, ordinaryPointEquiv_comp_choice, hornOrdinaryPointEquiv_comp_inverse]

/-- The iterated/horn point of an original pointed map is the projected curry followed by the
map from the original based mapping object of the iterated/horn pair. -/
theorem hornOrdinaryPoint_map {X Y : PointedCGWH.{u, v}} (f : X ⟶ Y) :
    ordinaryPoint iteratedCofibrantReplacement.{u, v} hornFibrantReplacement
        selfHomClassCompatibility ((π).map f) =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived iteratedCofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y := by
  rw [← ordinaryPoint_choice cofibrantReplacement fibrantReplacement selfHomClassCompatibility
    iteratedCofibrantReplacement hornFibrantReplacement, ordinaryPoint_map]
  have choice := NatTrans.congr_app (NatTrans.congr_app (originalToDerived_choice
    cofibrantReplacement iteratedCofibrantReplacement fibrantReplacement hornFibrantReplacement
    selfHomClassCompatibility) (op X)) Y
  rw [NatTrans.comp_app, NatTrans.comp_app] at choice
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun k ↦ (π).map (MonoidalClosed.curry' f) ≫ k) choice

/-- The literal round trip on the point of an original pointed map: through the enriched
comparison and its inverse it returns to the projected curry followed by the map from the
original based mapping object, whose actual ordinary preimage is the original map. -/
theorem ordinaryPointEquiv_roundTrip_map {X Y : PointedCGWH.{u, v}} (f : X ⟶ Y) :
    ordinaryPointEquiv _ _ ((π).map f) ≫ hornChoiceMap.{u, v} _ _ ≫
        hornChoiceInverseMap.{u, v} _ _ =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y := by
  rw [ordinaryPointEquiv_roundTrip, ordinaryPointEquiv_apply, ordinaryPoint_map]

theorem ordinaryPointEquiv_symm_roundTrip_map {X Y : PointedCGWH.{u, v}} (f : X ⟶ Y) :
    (ordinaryPointEquiv _ _).symm (hornOrdinaryPointEquiv _ _ ((π).map f) ≫
        hornChoiceInverseMap.{u, v} _ _) =
      (π).map f := by
  rw [hornOrdinaryPointEquiv_comp_inverse, Equiv.symm_apply_apply]

end PointedCGWH
