/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph
import MathlibExtTest.CategoryTheory.Tricategory.Fixtures

/-!
# Underlying-graph triequivalence-criterion tests

Focused checks for the internal-biequivalence API and the coherence-free
equivalence criterion using the terminal fixture: identity witnesses,
the criterion unfolding, `mkOfObligations`, and composition.
These tests layer only on `UnderlyingGraph`:
they never mention coherent trihomomorphisms.
-/
namespace CategoryTheory.Tricategory.UnderlyingGraphTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TricategoryStruct TricategoryData
open CategoryTheory.Tricategory.Fixtures

example (a : T0) :
    IsInternalBiequivalence (𝟙 a) :=
  isInternalBiequivalence_id a

example : IsUnderlyingGraphTriequivalenceCriterion (GraphHom.id (S := T0)) :=
  isUnderlyingGraphTriequivalenceCriterion_id

example (F : GraphHom T0 T0) :
    IsUnderlyingGraphTriequivalenceCriterion F ↔
      ((∀ a b : T0, (F.homPf a b).IsLocallyFull) ∧
        (∀ a b : T0, (F.homPf a b).IsLocallyFaithful) ∧
        (∀ a b : T0, (F.homPf a b).IsLocallyEssSurj) ∧
        (∀ a b : T0, (F.homPf a b).IsBiessentiallySurjective)) ∧
      IsTriessentiallySurjective F :=
  isUnderlyingGraphTriequivalenceCriterion_iff F

example : IsUnderlyingGraphTriequivalenceCriterion (GraphHom.id (S := T0)) :=
  let h := isUnderlyingGraphTriequivalenceCriterion_id (S := T0)
  IsUnderlyingGraphTriequivalenceCriterion.mkOfObligations
    (fun a b => (h.localBiequivalence a b).isLocalBiequivalence.locallyFull)
    (fun a b => (h.localBiequivalence a b).isLocalBiequivalence.locallyFaithful)
    (fun a b => (h.localBiequivalence a b).isLocalBiequivalence.locallyEssSurj)
    (fun a b => (h.localBiequivalence a b).biessSurj)
    isTriessentiallySurjective_id

example : IsUnderlyingGraphTriequivalenceCriterion
    ((GraphHom.id (S := T0)).comp (GraphHom.id (S := T0))) :=
  isUnderlyingGraphTriequivalenceCriterion_comp_of_surjective
    (F := GraphHom.id (S := T0)) (G := GraphHom.id (S := T0))
    isUnderlyingGraphTriequivalenceCriterion_id
    isUnderlyingGraphTriequivalenceCriterion_id Function.surjective_id

universe x₁ w₁ v₁ u₁

-- Generic with explicit universes.
example {B : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} B] {a b : B}
    (e : SpecifiedBiequivalence.{x₁, w₁, v₁, u₁} a b) :
    IsInternalBiequivalence.{x₁, w₁, v₁, u₁} e.hom :=
  @SpecifiedBiequivalence.isInternalBiequivalence B _ a b e

end CategoryTheory.Tricategory.UnderlyingGraphTests
