/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeQuiver
import MathlibExt.AlgebraicTopology.CategoricalSource.EnrichedCat

/-!
# The ordinary category of small simplicial enrichments

The carrier specializes the `EnrichedCat` category to simplicial
enrichments and uses enriched functors as its arrows. The ordinary
Composition is strictly associative;
the Hom categories and their noninvertible enriched transformations are
not collapsed or replaced by an assumed model structure.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment

/-- A bundled enriched category with object type `C : Type u` and enrichment over
`SSet.{u}`. -/
abbrev Carrier := EnrichedCat.{u, u + 1, u} SSet.{u}

/-- Regard a simplicial enriched category as a carrier. -/
abbrev Carrier.mk (C : EnrichedCat.{u, u + 1, u} SSet.{u}) : Carrier.{u} := C

/-- The enriched category, with its object type and Hom simplicial sets. -/
abbrev Carrier.toEnrichedCat (C : Carrier.{u}) : EnrichedCat.{u, u + 1, u} SSet.{u} := C

/-- Bundle a supplied enrichment, preserving its objects and all Hom simplices. -/
def of (C : Type u) [EnrichedCategory SSet.{u} C] : Carrier :=
  EnrichedCat.of SSet.{u} C

/-- The Hom map of a composite of enriched functors is the composite of their Hom maps, with the
second evaluated at the first functor's object images. -/
theorem comp_map {C D E : Carrier} (F : C ⟶ D) (G : D ⟶ E) (x y : C) :
    (F ≫ G).map x y = F.map x y ≫ G.map (F.obj x) (F.obj y) := rfl

end CategoryTheory.SimplicialEnrichment
