/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierReindexing
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectHomMaps

/-!
# Restriction of object labels in a simplicial category

For an arbitrary function `a : A → O`, restriction takes a simplicial category labelled by `O` to
one on object type `A`. Its Hom objects, identities, and composition are evaluated at the images
under `a`. Fixed-label enriched functors restrict by evaluating their Hom maps at those image pairs.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelRestriction

variable {A O : Type u} (a : A → O)

/--
For `D : FixedObjects O`, the enrichment on object type `A` obtained by evaluating `D` at the images
under `a`.
-/
def object (D : FixedObjects O) : FixedObjects A :=
  CarrierReindexing.object D.val (fun s => vertex D (a s))

/--
For `D : FixedObjects O` and `s : A`, the vertex labelled by `s` in the restricted enrichment is the
object `s`.
-/
@[simp]
theorem vertex_object (D : FixedObjects O) (s : A) : vertex (object a D) s = s := rfl

/--
For `D : FixedObjects O` and `s t : A`, the restricted Hom simplicial set is `hom D (a s) (a t)`.
-/
theorem hom_object (D : FixedObjects O) (s t : A) :
    hom (object a D) s t = hom D (a s) (a t) := rfl

/--
For `D : FixedObjects O` and `s : A`, the restricted enriched identity is the identity of `D` at `a
s`.
-/
theorem identity_object (D : FixedObjects O) (s : A) :
    identityMap (object a D) s = identityMap D (a s) := rfl

/--
For `D : FixedObjects O` and `s t r : A`, restricted composition is the composition of `D` at `a s`,
`a t`, and `a r`.
-/
theorem composition_object (D : FixedObjects O) (s t r : A) :
    compositionMap (object a D) s t r = compositionMap D (a s) (a t) (a r) := rfl

/--
For a fixed-label enriched functor `F : D ⟶ E`, its restriction to `A`, with Hom maps `homMap F (a
s) (a t)`.
-/
def map {D E : FixedObjects O} (F : D ⟶ E) : object a D ⟶ object a E :=
  ofHomMaps (fun s t => homMap F (a s) (a t))
    (fun s => identityMap_homMap F (a s))
    (fun s t r => compositionMap_homMap F (a s) (a t) (a r))

/--
For `F : D ⟶ E` and `s t : A`, the Hom map of its restriction is `homMap F (a s) (a t)`.
-/
@[simp]
theorem homMap_map {D E : FixedObjects O} (F : D ⟶ E) (s t : A) :
    homMap (map a F) s t = homMap F (a s) (a t) :=
  homMap_ofHomMaps _ _ _ s t

/--
For `F : D ⟶ E`, its restriction has identity object function on `A`.
-/
@[simp]
theorem map_obj {D E : FixedObjects O} (F : D ⟶ E) (s : A) :
    (map a F).val.obj s = s := by
  change vertex (object a E) (label (object a D) s) = s
  rw [← vertex_object a D s, label_vertex]
  rfl

/--
For `a : A → O`, the restriction functor from simplicial categories and fixed-label enriched maps on
`O` to those on `A`.
-/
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
