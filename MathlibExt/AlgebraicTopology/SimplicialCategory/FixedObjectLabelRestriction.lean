/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierReindexing
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomMaps

/-! # Enriched restriction along an arbitrary label map

The reindexed target is used literally. Its Hom objects, units
and compositions are the target values at the supplied images.
Fixed-object functors restrict to those same Hom maps. No injectivity,
surjectivity, fibrancy or model-comparison outcome is assumed.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelRestriction

variable {A O : Type u} (a : A → O)

/-- Reindex the enrichment along the specified object function. -/
def object (D : FixedObjects O) : FixedObjects A :=
  CarrierReindexing.object D.val (fun s => vertex D (a s))

/-- The vertex with source label s in the restricted enrichment is s. -/
@[simp]
theorem vertex_object (D : FixedObjects O) (s : A) : vertex (object a D) s = s := rfl

/-- Restriction keeps the Hom at both prescribed target labels. -/
theorem hom_object (D : FixedObjects O) (s t : A) :
    hom (object a D) s t = hom D (a s) (a t) := rfl

/-- The restricted identity at s is the enriched identity of D at a s. -/
theorem identity_object (D : FixedObjects O) (s : A) :
    identityMap (object a D) s = identityMap D (a s) := rfl

/-- Restricted composition at s, t and r is the composition of D at a s, a t and a r. -/
theorem composition_object (D : FixedObjects O) (s t r : A) :
    compositionMap (object a D) s t r = compositionMap D (a s) (a t) (a r) := rfl

/-- The restricted enriched functor fixes the objects A and has Hom maps
homMap F (a s) (a t). -/
def map {D E : FixedObjects O} (F : D ⟶ E) : object a D ⟶ object a E :=
  ofHomMaps (fun s t => homMap F (a s) (a t))
    (fun s => identityMap_homMap F (a s))
    (fun s t r => compositionMap_homMap F (a s) (a t) (a r))

/-- The restricted Hom map at s and t is homMap F (a s) (a t). -/
@[simp]
theorem homMap_map {D E : FixedObjects O} (F : D ⟶ E) (s t : A) :
    homMap (map a F) s t = homMap F (a s) (a t) :=
  homMap_ofHomMaps _ _ _ s t

/-- The restricted functor fixes each object s : A. -/
@[simp]
theorem map_obj {D E : FixedObjects O} (F : D ⟶ E) (s : A) :
    (map a F).val.obj s = s := by
  change vertex (object a E) (label (object a D) s) = s
  rw [← vertex_object a D s, label_vertex]
  rfl

/-- Reindexing along a sends fixed-label enrichments and their maps on O to enrichments and
maps on A. -/
def functor : FixedObjects O ⥤ FixedObjects A where
  obj := object a
  map := map a
  map_id D := by
    apply homMaps_ext
    intro s t
    simp
    rfl
  map_comp F G := by
    apply homMaps_ext
    intro s t
    simp
    rfl

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelRestriction
