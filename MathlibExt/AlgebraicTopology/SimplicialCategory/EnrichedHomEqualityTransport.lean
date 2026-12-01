/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import MathlibExt.CategoryTheory.Enriched.HomEqualityTransport

/-!
# Hom maps under functor and endpoint equalities

For simplicially enriched categories, equality of enriched functors identifies their Hom maps after
the induced equality transports on target objects. The Hom maps of any enriched functor also commute
with equality transports on source endpoints and their images under its object function.
-/

noncomputable section
universe u v w
open CategoryTheory

namespace CategoryTheory.EnrichedFunctor

variable {C : Type v} [EnrichedCategory SSet.{u} C]
variable {D : Type w} [EnrichedCategory SSet.{u} D]

/-- For simplicially enriched categories `C,D`, equal enriched functors `F = G` and objects `x,y`
of `C`, the Hom map of `F` followed by transport along the induced target-object equalities
equals the Hom map of `G`. -/
theorem homMap_transport_of_eq {F G : EnrichedFunctor SSet.{u} C D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (congrArg₂ (fun a b : D => (a ⟶[SSet.{u}] b))
      (congrArg (fun H => H.obj x) h) (congrArg (fun H => H.obj y) h)) = G.map x y := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]

end CategoryTheory.EnrichedFunctor
