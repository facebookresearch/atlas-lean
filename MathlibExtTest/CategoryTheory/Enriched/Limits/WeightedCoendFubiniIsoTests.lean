/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Enriched.Limits.WeightedCoendFubiniIso

/-!
# Full weighted Fubini clients

The inputs are arbitrary coupled enriched weights and diagrams. Every colimit
assumption names the selected row, mixed row, or outer presentation. The public
comparison has the actual product weighted coend as its endpoint and retains
the original two-coordinate generators in both directions.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory Enriched Limits
open scoped MonoidalClosed

universe uV vV uA uB

namespace WeightedCoendFubiniIsoClients

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V]
  {A : Type uA} [EnrichedCategory V A]
  {B : Type uB} [EnrichedCategory V B]
  (W : EnrichedFunctor V (A × B)ᵒᵖ V) (F : EnrichedFunctor V (A × B) V)
  [∀ a, HasCoproduct (weightedCoend.Fubini.rowRelations W F a)]
  [∀ a, HasCoproduct (weightedCoend.Fubini.rowObjects W F a)]
  [∀ a, HasCoequalizer (weightedCoend.Fubini.rowLeft W F a)
    (weightedCoend.Fubini.rowRight W F a)]
  [∀ aa, HasCoproduct (weightedCoend.Fubini.mixedRelations W F aa)]
  [∀ aa, HasCoproduct (weightedCoend.Fubini.mixedObjects W F aa)]
  [∀ aa, HasCoequalizer (weightedCoend.Fubini.mixedLeft W F aa)
    (weightedCoend.Fubini.mixedRight W F aa)]
  [HasCoproduct (weightedCoend.Fubini.outerObjects W F)]
  [HasCoproduct (weightedCoend.Fubini.outerRelations W F)]
  [HasCoequalizer (weightedCoend.Fubini.outerLeft W F) (weightedCoend.Fubini.outerRight W F)]
  [HasCoproduct (weightedCoend.objects W F)]
  [HasCoproduct (weightedCoend.relations W F)]
  [HasCoequalizer (weightedCoend.leftMap W F) (weightedCoend.rightMap W F)]
  [HasCoproduct (weightedCoend.Fubini.simultaneousRelations W F)]
  [HasCoequalizer (weightedCoend.Fubini.simultaneousLeft W F)
    (weightedCoend.Fubini.simultaneousRight W F)]

example : weightedCoend.Fubini.iteratedCoend W F ≅ weightedCoend W F :=
  weightedCoend.fubiniIso W F

example (a : A) (b : B) :
    weightedCoend.Fubini.iteratedGenerator W F a b ≫ (weightedCoend.fubiniIso W F).hom =
      weightedCoend.ι W F (a, b) :=
  weightedCoend.fubiniIso_hom_generator W F a b

example (a : A) (b : B) :
    weightedCoend.ι W F (a, b) ≫ (weightedCoend.fubiniIso W F).inv =
      weightedCoend.Fubini.iteratedGenerator W F a b :=
  weightedCoend.fubiniIso_inv_generator W F a b

example : (weightedCoend.fubiniIso W F).hom ≫ (weightedCoend.fubiniIso W F).inv = 𝟙 _ :=
  (weightedCoend.fubiniIso W F).hom_inv_id

example : (weightedCoend.fubiniIso W F).inv ≫ (weightedCoend.fubiniIso W F).hom = 𝟙 _ :=
  (weightedCoend.fubiniIso W F).inv_hom_id

example : True := by
  fail_if_success exact (inferInstance : Category A)
  fail_if_success exact (inferInstance : Category B)
  fail_if_success exact (inferInstance : MonoidalCategory A)
  fail_if_success exact (inferInstance : MonoidalCategory B)
  fail_if_success exact (inferInstance : SymmetricCategory V)
  fail_if_success exact (inferInstance : IsSeparator (𝟙_ V))
  fail_if_success exact (inferInstance : HasColimits V)
  trivial

end WeightedCoendFubiniIsoClients
