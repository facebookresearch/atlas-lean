/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCategory
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Evaluation of underlying morphisms

For a simplicially enriched category `C`, a morphism in its underlying ordinary category is a map
from the simplicial tensor unit to a Hom object. Evaluating this map at the unique unit simplex in
degree `q` defines an ordinary functor to `ScalarObject C q`. Its object function preserves the
object labels, and it preserves identities and composition.
-/

noncomputable section
universe u v
open CategoryTheory MonoidalCategory

namespace SSet
variable (C : Type v) [EnrichedCategory SSet.{u} C]

/-- For a simplicially enriched category `C` and degree `q`, the functor from its underlying
ordinary category to `ScalarObject C q` obtained by evaluating each unit-valued Hom map at
`PUnit.unit`. -/
def unitScalarFunctor (q : SimplexCategoryᵒᵖ) :
    ForgetEnrichment SSet.{u} C ⥤ ScalarObject C q where
  obj x := ⟨ForgetEnrichment.to SSet.{u} x⟩
  map f := (ForgetEnrichment.homTo SSet.{u} f).app q PUnit.unit
  map_id x := congrArg (fun h => h.app q PUnit.unit) (ForgetEnrichment.homTo_id SSet.{u} x)
  map_comp f g := congrArg (fun h => h.app q PUnit.unit) (ForgetEnrichment.homTo_comp SSet.{u} f g)

/-- For a simplicially enriched category `C`, degree `q` and underlying morphism `f : x ⟶ y`, its
degreewise image is `(ForgetEnrichment.homTo SSet f).app q PUnit.unit`. -/
theorem unitScalarFunctor_map (q : SimplexCategoryᵒᵖ)
    {x y : ForgetEnrichment SSet.{u} C} (f : x ⟶ y) :
    (unitScalarFunctor C q).map f = (ForgetEnrichment.homTo SSet.{u} f).app q PUnit.unit := rfl

/-- For a simplicially enriched category `C`, degree `q` and underlying object `x`, the object
label of its image under `unitScalarFunctor C q` is `ForgetEnrichment.to SSet x`. -/
theorem unitScalarFunctor_obj (q : SimplexCategoryᵒᵖ) (x : ForgetEnrichment SSet.{u} C) :
    ((unitScalarFunctor C q).obj x).obj = ForgetEnrichment.to SSet.{u} x := rfl

end SSet
