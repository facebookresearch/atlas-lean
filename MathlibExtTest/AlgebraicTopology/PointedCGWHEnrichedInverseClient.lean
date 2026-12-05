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
import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementComparisonInverse

/-!
# Enriched replacement-choice comparison of the pointed CGWH derived self-enrichment

The generic replacement-choice enriched functor and its inverse are applied to the two native
pairs of replacements of `PointedCGWH = Under CGWH.point`:

* the actual pair: the original CGWH small-object cofibrant replacement read on pointed arrows,
  with the identity fibrant replacement;
* an independently chosen pair: the two-fold cofibrant replacement `commonQC q₁ q₁`, with the horn
  small-object fibrant replacement `PointedCGWH.hornFibrantReplacement`.

Both enrichments are the derived self-enrichments of the pointed homotopy category over the
derived smash product, from the literal smash/based-Hom self-enrichment data. The client checks
the literal derived identity of `S⁰`, the derived composition at an arbitrary middle pointed space,
and the two inverse composites.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

universe u v

noncomputable section

namespace PointedCGWHEnrichedInverseClient

open ChosenDerivedEnrichedComposition ChosenEnrichedHomLocalization EnrichedReplacementChoiceIso
open EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

/-- The actual cofibrant replacement. -/
abbrev q₁ : CofibrantReplacementData (C := PointedCGWH.{u, v}) := PointedCGWH.cofibrantReplacement
/-- The actual (identity) fibrant replacement. -/
abbrev r₁ : FibrantReplacementData (C := PointedCGWH.{u, v}) := PointedCGWH.fibrantReplacement
/-- The independently chosen two-fold cofibrant replacement. -/
abbrev q₂ : CofibrantReplacementData (C := PointedCGWH.{u, v}) := commonQC q₁ q₁
/-- The independently chosen horn small-object fibrant replacement. -/
abbrev r₂ : FibrantReplacementData (C := PointedCGWH.{u, v}) := PointedCGWH.hornFibrantReplacement
/-- The literal self-enrichment Hom class conditions. -/
abbrev h : HomClassCompatibility (V := PointedCGWH.{u, v}) (C := PointedCGWH.{u, v}) :=
  PointedCGWH.selfHomClassCompatibility

/-- The derived smash product of the pointed homotopy category. -/
@[instance_reducible]
def derivedSmash : MonoidalCategory (Ho) :=
  DerivedTensorSource.MonoidalHo.monoidalCategory q₁.{u, v}

attribute [local instance] derivedSmash

/-- The lax monoidal projection for the derived smash product. -/
@[instance_reducible]
def projectionLax : (π).LaxMonoidal :=
  DerivedTensorSource.MonoidalHo.projectionLaxMonoidal q₁.{u, v}

attribute [local instance] projectionLax

/-- The enriched comparison from the actual pair to the independently chosen pair. -/
def forward :
    @EnrichedFunctor (Ho) _ _ (Ho) (enrichment q₁.{u, v} r₁ h) (Ho) (enrichment q₂ r₂ h) :=
  replacementChoiceFunctor q₁ r₁ h q₂ r₂

/-- The reversed enriched comparison. -/
def backward :
    @EnrichedFunctor (Ho) _ _ (Ho) (enrichment q₂.{u, v} r₂ h) (Ho) (enrichment q₁ r₁ h) :=
  replacementChoiceFunctor q₂ r₂ h q₁ r₁

/-- The forward Hom maps are exactly the derived choice comparison. -/
example (X Y : Ho) :
    @EnrichedFunctor.map (Ho) _ _ (Ho) (enrichment q₁.{u, v} r₁ h) (Ho) (enrichment q₂ r₂ h)
        forward X Y = ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y :=
  rfl

/-- The backward Hom maps are exactly the inverse of the forward ones. -/
example (X Y : Ho) :
    @EnrichedFunctor.map (Ho) _ _ (Ho) (enrichment q₂.{u, v} r₂ h) (Ho) (enrichment q₁ r₁ h)
        backward X Y = ((derivedChoiceIso q₁ q₂ r₁ r₂ h).inv.app (op X)).app Y :=
  replacementChoiceFunctor_reverse_map q₁ r₁ h q₂ r₂ X Y

/-- Forward then backward is the identity enriched functor of the actual derived
self-enrichment. -/
example :
    @EnrichedFunctor.comp (Ho) _ _ (Ho) (Ho) (Ho) (enrichment q₁.{u, v} r₁ h)
        (enrichment q₂ r₂ h) (enrichment q₁ r₁ h) forward backward =
      @EnrichedFunctor.id (Ho) _ _ (Ho) (enrichment q₁ r₁ h) :=
  replacementChoiceFunctor_comp_reverse q₁ r₁ h q₂ r₂

/-- Backward then forward is the identity enriched functor of the independent derived
self-enrichment. -/
example :
    @EnrichedFunctor.comp (Ho) _ _ (Ho) (Ho) (Ho) (enrichment q₂.{u, v} r₂ h)
        (enrichment q₁ r₁ h) (enrichment q₂ r₂ h) backward forward =
      @EnrichedFunctor.id (Ho) _ _ (Ho) (enrichment q₂ r₂ h) :=
  replacementChoiceFunctor_reverse_comp q₁ r₁ h q₂ r₂

/-- The projected `S⁰` in the pointed homotopy category. -/
abbrev sphereZero : Ho := (π).obj (𝟙_ PointedCGWH.{u, v})

/-- The comparison carries the actual derived identity of `S⁰` to the independent one. -/
example :
    @eId (Ho) _ _ (Ho) (enrichment q₁.{u, v} r₁ h) sphereZero ≫
        ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op sphereZero)).app sphereZero =
      @eId (Ho) _ _ (Ho) (enrichment q₂ r₂ h) sphereZero :=
  derivedChoiceIso_map_id q₁ r₁ h q₂ r₂ sphereZero

/-- The actual derived identity of `S⁰`, read in the actual coordinates, is the lax unit
followed by the projected curried replacement map `q₁ S⁰` (the fibrant replacement is the
identity). -/
example :
    @eId (Ho) _ _ (Ho) (enrichment q₁.{u, v} r₁ h) sphereZero ≫
        (valueIso q₁ r₁ h (𝟙_ PointedCGWH.{u, v}) (𝟙_ PointedCGWH.{u, v})).hom =
      Functor.LaxMonoidal.ε (π) ≫
        (π).map (MonoidalClosed.curry' (q₁.q.app (𝟙_ PointedCGWH.{u, v}) ≫ 𝟙 _)) :=
  identity_valueIso q₁ r₁ h (𝟙_ PointedCGWH.{u, v})

/-- The independent derived identity of `S⁰`, in its coordinates: the curried two-fold counit
followed by the horn small-object unit. -/
example :
    @eId (Ho) _ _ (Ho) (enrichment q₂.{u, v} r₂ h) sphereZero ≫
        (valueIso q₂ r₂ h (𝟙_ PointedCGWH.{u, v}) (𝟙_ PointedCGWH.{u, v})).hom =
      Functor.LaxMonoidal.ε (π) ≫
        (π).map (MonoidalClosed.curry'
          (q₂.q.app (𝟙_ PointedCGWH.{u, v}) ≫ r₂.r.app (𝟙_ PointedCGWH.{u, v}))) :=
  identity_valueIso q₂ r₂ h (𝟙_ PointedCGWH.{u, v})

/-- The original projected identity of `S⁰`, the based map `S⁰ → ihom S⁰ S⁰`, maps to the
derived identity of each choice. -/
example :
    Functor.LaxMonoidal.ε (π) ≫ (π).map (MonoidalClosed.id (𝟙_ PointedCGWH.{u, v})) ≫
        ((originalToDerived q₂.{u, v} r₂ h).app (op (𝟙_ PointedCGWH.{u, v}))).app
          (𝟙_ PointedCGWH.{u, v}) =
      @eId (Ho) _ _ (Ho) (enrichment q₂ r₂ h) sphereZero :=
  originalToDerived_map_id q₂ r₂ h (𝟙_ PointedCGWH.{u, v})

/-- The comparison preserves derived composition at arbitrary objects of the pointed homotopy
category. -/
example (X Y Z : Ho) :
    @eComp (Ho) _ _ (Ho) (enrichment q₁.{u, v} r₁ h) X Y Z ≫
        ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Z =
      (((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y ⊗ₘ
        ((derivedChoiceIso q₁ q₂ r₁ r₂ h).hom.app (op Y)).app Z) ≫
      @eComp (Ho) _ _ (Ho) (enrichment q₂ r₂ h) X Y Z :=
  derivedChoiceIso_map_comp q₁ r₁ h q₂ r₂ X Y Z

/-- At an arbitrary middle pointed space `Y` (every pointed CGWH space is fibrant), the original
projected composition of based mapping objects maps to the independent derived composition. -/
example (X Y Z : PointedCGWH.{u, v}) :
    let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
    (Functor.LaxMonoidal.μ (π) _ _ ≫ (π).map (MonoidalClosed.comp X Y Z)) ≫
        ((originalToDerived q₂.{u, v} r₂ h).app (op X)).app Z =
      (((originalToDerived q₂ r₂ h).app (op X)).app Y ⊗ₘ
        ((originalToDerived q₂ r₂ h).app (op Y)).app Z) ≫
      @eComp (Ho) _ _ (Ho) (enrichment q₂ r₂ h) ((π).obj X) ((π).obj Y) ((π).obj Z) :=
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  originalToDerived_map_comp q₂ r₂ h X Y Z

/-- The comparison commutes with the maps from the original based mapping objects. -/
example :
    originalToDerived q₁.{u, v} r₁ h ≫
        ((((Functor.whiskeringLeft₂ (Ho)).obj (π).op).obj (π)).map
          (derivedChoiceIso q₁ q₂ r₁ r₂ h).hom) =
      originalToDerived q₂ r₂ h :=
  originalToDerived_choice q₁ q₂ r₁ r₂ h

end PointedCGWHEnrichedInverseClient

end
