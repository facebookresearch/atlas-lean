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
# Small simplicial categories

The category of small simplicial categories has bundled simplicial enrichments as objects and
enriched functors as morphisms. Composition acts by composition of object functions and of Hom maps,
with the second Hom map evaluated at the first functor's object images.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment

/-- A bundled category enriched over `SSet.{u}` with object type in `Type u`. -/
abbrev Carrier := EnrichedCat.{u, u + 1, u} SSet.{u}

/-- For `C : Type u` equipped with an enrichment over `SSet.{u}`, the bundled small simplicial
category with object type `C` and that enrichment. -/
def of (C : Type u) [EnrichedCategory SSet.{u} C] : Carrier :=
  EnrichedCat.of SSet.{u} C

/-- For enriched functors `F : C ⟶ D`, `G : D ⟶ E` and objects `x,y` of `C`, the Hom map of their
composite is `F.map x y ≫ G.map (F.obj x) (F.obj y)`. -/
theorem comp_map {C D E : Carrier} (F : C ⟶ D) (G : D ⟶ E) (x y : C) :
    (F ≫ G).map x y = F.map x y ≫ G.map (F.obj x) (F.obj y) := rfl

end CategoryTheory.SimplicialEnrichment
