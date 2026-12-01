/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelReadback

/-!
# Projections from a restricted enrichment

For `a : A → O`, the enrichment restricted from `D : FixedObjects O` projects to `D.val` with object
function `s ↦ vertex D (a s)` and identity Hom maps. These projections commute with fixed-label
enriched functors; restriction of a functor is its fixed-label expression through this projection.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelRestriction

variable {A O : Type u} (a : A → O)

/--
For `D : FixedObjects O`, the enriched projection from its restriction along `a` to `D.val`.
-/
def projection (D : FixedObjects O) : (object a D).val ⟶ D.val :=
  CarrierReindexing.toTarget D.val (fun s => vertex D (a s))

/--
For `D : FixedObjects O` and label `s : A`, the restriction projection sends `s` to `vertex D (a
s)`.
-/
theorem projection_obj (D : FixedObjects O) (s : A) :
    (projection a D).obj s = vertex D (a s) := rfl

/--
For `F : C ⟶ D` and label `s : A`, projection from the restriction of `C` followed by `F.val` sends
`s` to `vertex D (a s)`.
-/
theorem map_object_eq {C D : FixedObjects O} (F : C ⟶ D) (s : A) :
    (projection a C ≫ F.val).obj (vertex (object a C) s) = vertex D (a s) :=
  map_vertex F (a s)

/--
For `F : C ⟶ D`, its restricted fixed-label map is the readback of `projection a C ≫ F.val` through
the object equations at every label in `A`.
-/
theorem map_as_readback {C D : FixedObjects O} (F : C ⟶ D) :
    map a F = CarrierLabelReadback.map (object a C) (fun s => vertex D (a s))
      (projection a C ≫ F.val) (map_object_eq a F) := by
  apply homMaps_ext
  intro s t
  have h := CarrierLabelReadback.homMap_map (object a C) (fun x => vertex D (a x))
    (projection a C ≫ F.val) (map_object_eq a F) s t
  have h' : CarrierLabelReadback.originalHom (object a C) (fun x => vertex D (a x))
      (projection a C ≫ F.val) (map_object_eq a F) s t = homMap F (a s) (a t) := by
    change (𝟙 _ ≫ F.val.map (vertex C (a s)) (vertex C (a t))) ≫ eqToHom _ =
      F.val.map (vertex C (a s)) (vertex C (a t)) ≫ eqToHom _
    exact congrArg (fun G => G ≫ eqToHom
      (by rw [map_vertex F (a s), map_vertex F (a t)]; rfl))
      (Category.id_comp (F.val.map (vertex C (a s)) (vertex C (a t))))
  exact (homMap_map a F s t).trans (h.trans h').symm

/--
For `F : C ⟶ D`, restriction and projection satisfy `(map a F).val ≫ projection a D = projection a C
≫ F.val`.
-/
theorem projection_naturality {C D : FixedObjects O} (F : C ⟶ D) :
    (map a F).val ≫ projection a D = projection a C ≫ F.val :=
  (congrArg (fun G : object a C ⟶ object a D => G.val ≫ projection a D)
    (map_as_readback a F)).trans
      (CarrierLabelReadback.map_fac (object a C) (fun s => vertex D (a s))
        (projection a C ≫ F.val) (map_object_eq a F))

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelRestriction
