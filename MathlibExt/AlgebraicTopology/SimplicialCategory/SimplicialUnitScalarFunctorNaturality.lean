/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.SimplicialUnitScalarFunctor

/-!
# Naturality of underlying-morphism evaluation

For an enriched functor `F : C ⟶ D`, evaluation of the induced underlying morphisms in any simplex
degree agrees with the ordinary degreewise functor of `F`. Equivalently, evaluation of a unit-valued
Hom map followed by the Hom component of `F` equals evaluation of its underlying image.
-/

noncomputable section
universe u v w
open CategoryTheory MonoidalCategory

namespace SSet
variable {C : Type v} [EnrichedCategory SSet.{u} C]
  {D : Type w} [EnrichedCategory SSet.{u} D]

/-- For an enriched functor `F : C ⟶ D`, degree `q` and underlying morphism `f` of `C`, evaluation
of `F.forget.map f` equals `scalarFunctor F q` applied to the evaluation of `f`. -/
theorem unitScalarFunctor_forget_map (F : EnrichedFunctor SSet.{u} C D) (q : SimplexCategoryᵒᵖ)
    {x y : ForgetEnrichment SSet.{u} C} (f : x ⟶ y) :
    (unitScalarFunctor D q).map (F.forget.map f) =
      (scalarFunctor F q).map ((unitScalarFunctor C q).map f) := rfl

/-- For an enriched functor `F : C ⟶ D`, degree `q`, objects `x,y` and map `f` from the tensor
unit to their Hom object, evaluation of its underlying image under `F` equals `(F.map x y).app
q (f.app q PUnit.unit)`. -/
theorem unitScalarFunctor_forget_hom (F : EnrichedFunctor SSet.{u} C D) (q : SimplexCategoryᵒᵖ)
    {x y : C} (f : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    (unitScalarFunctor D q).map (F.forget.map (ForgetEnrichment.homOf SSet.{u} f)) =
      (F.map x y).app q (f.app q PUnit.unit) := rfl

end SSet
