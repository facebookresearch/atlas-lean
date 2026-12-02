/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelExtension
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelReadback

/-!
# The enriched inclusion into label pushforward

For `a : A → O` and `C : FixedObjects A`, the label-pushforward unit gives an enriched functor from
`C.val` to the pushforward carrier. It sends the vertex labelled by `s` to the vertex labelled by `a
s`. Its factorization and uniqueness equations translate the pushforward universal property to
enriched carrier maps.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward

variable {A O : Type u} (a : A → O) (C : FixedObjects A)

/--
For `a : A → O` and `C : FixedObjects A`, the enriched functor from `C.val` to its label pushforward
with vertex map induced by `a`.
-/
def carrierUnit : C.val ⟶ (object a C).val :=
  (unit a C).val ≫ CarrierReindexing.toTarget (object a C).val
    (fun s => vertex (object a C) (a s))

/--
For a label `s : A`, the enriched pushforward unit sends `vertex C s` to the pushforward vertex
labelled by `a s`.
-/
theorem carrierUnit_vertex (s : A) :
    (carrierUnit a C).obj (vertex C s) = vertex (object a C) (a s) :=
  congrArg (fun t => vertex (object a C) (a t)) (map_vertex (unit a C) s)

variable {D : FixedObjects O}

/--
For a fixed-label map `G` from the pushforward to `D`, the restricted unit composite followed by
target projection equals `carrierUnit a C ≫ G.val`.
-/
theorem carrierUnit_projection (G : object a C ⟶ D) :
    (unit a C ≫ LabelRestriction.map a G).val ≫
      CarrierReindexing.toTarget D.val (fun s => vertex D (a s)) =
        carrierUnit a C ≫ G.val := by
  change ((unit a C).val ≫ (LabelRestriction.map a G).val) ≫
    CarrierReindexing.toTarget D.val (fun s => vertex D (a s)) =
      ((unit a C).val ≫ CarrierReindexing.toTarget (object a C).val
        (fun s => vertex (object a C) (a s))) ≫ G.val
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => (unit a C).val ≫ k)
      (CarrierLabelExtension.restriction_projection a G)).trans (Category.assoc _ _ _).symm)

/--
For a fixed-label map `F` from `C` to the restriction of `D`, the enriched unit followed by its
extension equals `F.val` followed by the target projection.
-/
theorem carrierUnit_desc (F : C ⟶ LabelRestriction.object a D) :
    carrierUnit a C ≫ (desc a C F).val =
      F.val ≫ CarrierReindexing.toTarget D.val (fun s => vertex D (a s)) := by
  have h := congrArg (fun G : C ⟶ LabelRestriction.object a D =>
    G.val ≫ CarrierReindexing.toTarget D.val (fun s => vertex D (a s))) (unit_desc a C F)
  exact (carrierUnit_projection a C (desc a C F)).symm.trans h

/--
For maps from the label pushforward of `C` to `D`, precomposition with `carrierUnit a C` is
injective.
-/
theorem carrierUnit_ext :
    Function.Injective (fun G : object a C ⟶ D => carrierUnit a C ≫ G.val) := by
  intro F G h
  apply (homEquiv a C D).injective
  apply CarrierLabelMaps.projection_injective (fun s => vertex D (a s))
  exact (carrierUnit_projection a C F).trans (h.trans (carrierUnit_projection a C G).symm)

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
