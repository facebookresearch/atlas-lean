/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHSelfEnrichment
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHFibrantReplacement
import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceProjection
import MathlibExt.AlgebraicTopology.ModelCategory.ChosenDerivedEnrichedComposition
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceNaturality

/-!
# Replacement-choice comparison of the pointed CGWH self-enriched derived Hom

The first choice is the actual pair `(PointedCGWH.cofibrantReplacement,
PointedCGWH.fibrantReplacement)`: the original CGWH small-object factorization on pointed arrows
and the identity. The second, independently chosen pair uses the common two-fold cofibrant
replacement of `EnrichedReplacementChoiceIso.commonQC` and the horn small-object fibrant
replacement `PointedCGWH.hornFibrantReplacement`. The canonical #17756 comparison is instantiated
on the literal pointed self-enrichment; its components are read as native based mapping-object
precomposition and postcomposition maps.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

universe u v

noncomputable section

namespace PointedCGWHEnrichedReplacementChoiceClient

open ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

/-- The actual first cofibrant replacement. -/
abbrev q₁ : CofibrantReplacementData (C := PointedCGWH.{u, v}) := PointedCGWH.cofibrantReplacement
/-- The actual first (identity) fibrant replacement. -/
abbrev r₁ : FibrantReplacementData (C := PointedCGWH.{u, v}) := PointedCGWH.fibrantReplacement
/-- The independently chosen two-fold cofibrant replacement. -/
abbrev q₂ : CofibrantReplacementData (C := PointedCGWH.{u, v}) := commonQC q₁ q₁
/-- The independently chosen horn small-object fibrant replacement. -/
abbrev r₂ : FibrantReplacementData (C := PointedCGWH.{u, v}) := PointedCGWH.hornFibrantReplacement
/-- The literal self-enrichment Hom class conditions. -/
abbrev h : HomClassCompatibility (V := PointedCGWH.{u, v}) (C := PointedCGWH.{u, v}) :=
  PointedCGWH.selfHomClassCompatibility

/-- The second fibrant replacement is genuinely different: its functor is the horn
small-object middle object, not the identity. -/
example (X : PointedCGWH.{u, v}) :
    (r₂.R.obj X).right =
      CGWH.cofibrantGenerationData.{u, v}.fibrantFactorizationData.Z.obj
        ((Under.underlyingArrow CGWH.point.{u, v}).obj (Arrow.mk (terminal.from X))) :=
  rfl

/-- The canonical comparison of the two derived self-enriched Hom bifunctors. -/
def choiceIso : derived q₁.{u, v} r₁ h ≅ derived q₂ r₂ h :=
  derivedChoiceIso q₁ q₂ r₁ r₂ h

/-- The first path component is native: precomposition by the second replacement counit on the
based mapping object, then postcomposition by the horn replacement unit. -/
example (X Y : PointedCGWH.{u, v}) :
    ((firstPath q₁.{u, v} q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (π).map ((MonoidalClosed.pre (q₂.q.app (q₁.Q.obj X))).app Y ≫
        (ihom ((q₁.Q ⋙ q₂.Q).obj X)).map (r₂.r.app Y)) := by
  rw [firstPath_app, MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  rfl

/-- The second path component is native: precomposition by `Q₂` of the first counit, then
postcomposition by `R₂` of the identity unit. -/
example (X Y : PointedCGWH.{u, v}) :
    ((secondPath q₁.{u, v} q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (π).map ((MonoidalClosed.pre (q₂.Q.map (q₁.q.app X))).app (r₂.R.obj Y) ≫
        (ihom ((q₁.Q ⋙ q₂.Q).obj X)).map (r₂.R.map (r₁.r.app Y))) := by
  rw [secondPath_app, MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]

/-- The raw comparison commutes with the maps from the original based mapping object. -/
example (X Y : PointedCGWH.{u, v}) :
    (π).map (ReplacementEnrichedHomMap.homMap q₁.{u, v}.q r₁.r X Y) ≫
        ((rawChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (π).map (ReplacementEnrichedHomMap.homMap q₂.{u, v}.q r₂.r X Y) :=
  rawChoiceIso_homMap q₁ q₂ r₁ r₂ h X Y

/-- The derived comparison commutes with the maps from the original based mapping objects, in
both variables. -/
example :
    EnrichedReplacementChoiceNaturality.originalToDerived q₁.{u, v} r₁ h ≫
        ((((Functor.whiskeringLeft₂ (Ho)).obj (π).op).obj (π)).map (choiceIso.{u, v}).hom) =
      EnrichedReplacementChoiceNaturality.originalToDerived q₂ r₂ h :=
  EnrichedReplacementChoiceNaturality.originalToDerived_choice q₁ q₂ r₁ r₂ h

/-- The derived smash product of the pointed homotopy category. -/
@[instance_reducible]
def derivedSmash : MonoidalCategory (Ho) :=
  DerivedTensorSource.MonoidalHo.monoidalCategory q₁.{u, v}

/-- The lax monoidal projection for the derived smash product. -/
@[instance_reducible]
def projectionLax : letI := derivedSmash.{u, v}; (π).LaxMonoidal :=
  DerivedTensorSource.MonoidalHo.projectionLaxMonoidal q₁.{u, v}

/-- The derived self-enrichment for either replacement pair. -/
@[instance_reducible]
def selfEnrichment (q : CofibrantReplacementData (C := PointedCGWH.{u, v}))
    (r : FibrantReplacementData (C := PointedCGWH.{u, v})) :
    letI := derivedSmash.{u, v}; EnrichedCategory (Ho) (Ho) := by
  letI := derivedSmash.{u, v}
  letI := projectionLax.{u, v}
  exact ChosenDerivedEnrichedComposition.enrichment q r h

/-- The enriched Hom objects of the two derived self-enrichments are identified by the canonical
comparison. -/
def homObjectIso (X Y : Ho) :
    letI := derivedSmash.{u, v}
    @EnrichedCategory.Hom (Ho) _ _ (Ho) (selfEnrichment q₁.{u, v} r₁) X Y ≅
      @EnrichedCategory.Hom (Ho) _ _ (Ho) (selfEnrichment q₂.{u, v} r₂) X Y :=
  (choiceIso.app (op X)).app Y

/-- The independently chosen derived self-enrichment has the literal identity formula. -/
example (X : Ho) :
    letI := derivedSmash.{u, v}
    letI := projectionLax.{u, v}
    @eId (Ho) _ _ (Ho) (selfEnrichment q₂.{u, v} r₂) X =
      Functor.LaxMonoidal.ε (π) ≫
        (π).map (eId PointedCGWH.{u, v}
          ((BifibrantEnrichedHomComparison.bifibrant q₂ r₂).obj
            (ChosenDerivedEnrichedComposition.sourceObject X))) ≫
          (ChosenDerivedEnrichedComposition.homIso q₂ r₂ h X X).inv := by
  let := derivedSmash.{u, v}
  let := projectionLax.{u, v}
  exact ChosenDerivedEnrichedComposition.identity_formula _ _ _ X

end PointedCGWHEnrichedReplacementChoiceClient

end
