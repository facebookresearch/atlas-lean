/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLimitLabelDiagram
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLimits

/-!
# A limit cone for simplicial categories

Let `F : J ⥤ Carrier.{u}` be indexed by a small category. Assume that its object-set diagram has a
limit in `Type u` and that `SSet.{u}` has limits of shape `J`. Reindex the stage enrichments on
compatible object labels and take their Hom-wise limit. The resulting simplicial category has
enriched projections forming a cone over `F`.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.CarrierLimit
open FixedObjects

variable {J : Type v} [SmallCategory J] (F : J ⥤ Carrier.{u})
variable [HasLimit (F ⋙ forgetObjects)] [HasLimitsOfShape J SSet.{u}]

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The object-label type of the limit in `Type u` of `F ⋙ forgetObjects`.
-/
abbrev labels : Type u := limit (F ⋙ forgetObjects)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The diagram obtained by reindexing each stage enrichment on the compatible object labels.
-/
abbrev diagram : J ⥤ FixedObjects (labels F) :=
  CarrierLimitLabelDiagram.functor F (limit.cone (F ⋙ forgetObjects))

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The fixed-label simplicial category obtained by taking the Hom-wise limit of `diagram F`.
-/
abbrev fixedObject : FixedObjects (labels F) := HomLimit.object (diagram F)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The simplicial category underlying `fixedObject F`.
-/
abbrev object : Carrier.{u} := (fixedObject F).val

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The equivalence between the object type of `object F` and the compatible-label type `labels F`.
-/
def objectsEquiv : object F ≃ labels F := (verticesEquiv (fixedObject F)).symm

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For labels `x` and `y`, the Hom simplicial set of `fixedObject F` is the limit of `homDiagram
(diagram F) x y`.
-/
theorem object_hom (x y : labels F) :
    hom (fixedObject F) x y = limit (homDiagram (diagram F) x y) := rfl

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For `j : J`, the enriched projection from `object F` to `F.obj j`.
-/
def projection (j : J) : object F ⟶ F.obj j :=
  (HomLimit.projection (diagram F) j).val ≫
    CarrierLimitLabelDiagram.projection F (limit.cone (F ⋙ forgetObjects)) j

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The object function of the projection at stage `j` is the stage projection of the object-set limit.
-/
theorem projection_obj (j : J) (x : labels F) :
    (projection F j).obj (vertex (fixedObject F) x) = (limit.π (F ⋙ forgetObjects) j) x :=
  congrArg (CarrierLimitLabelDiagram.label F (limit.cone (F ⋙ forgetObjects)) j)
    (map_vertex (HomLimit.projection (diagram F) j) x)

private theorem heq_comp_eqToHom {A B C : SSet.{u}} (f : A ⟶ B) (h : B = C) :
    HEq (f ≫ eqToHom h) f := by
  cases h
  rw [eqToHom_refl, Category.comp_id]

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
At labels `x` and `y`, the Hom map of the stage-`j` projection is heterogeneously equal to the
corresponding Hom-limit projection.
-/
theorem projection_hom (j : J) (x y : labels F) :
    HEq ((projection F j).map (vertex (fixedObject F) x) (vertex (fixedObject F) y))
      (limit.π (homDiagram (diagram F) x y) j) := by
  let p := HomLimit.projection (diagram F) j
  let e : (p.val.obj (vertex (fixedObject F) x) ⟶[SSet.{u}]
      p.val.obj (vertex (fixedObject F) y)) = hom ((diagram F).obj j) x y := by
    rw [map_vertex p x, map_vertex p y]
  have h : HEq (p.val.map (vertex (fixedObject F) x) (vertex (fixedObject F) y))
      (limit.π (homDiagram (diagram F) x y) j) :=
    (heq_comp_eqToHom _ e).symm.trans
      (heq_of_eq (HomLimit.homMap_projection (diagram F) j x y))
  change HEq (p.val.map (vertex (fixedObject F) x) (vertex (fixedObject F) y) ≫ 𝟙 _)
    (limit.π (homDiagram (diagram F) x y) j)
  exact (heq_of_eq (Category.comp_id _)).trans h

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The cone over `F` with point `object F` and the enriched stage projections.
-/
def cone : Cone F where
  pt := object F
  π := {
    app := projection F
    naturality j k f := by
      change 𝟙 (object F) ≫ projection F k = projection F j ≫ F.map f
      have h : (HomLimit.projection (diagram F) j).val ≫ ((diagram F).map f).val =
          (HomLimit.projection (diagram F) k).val :=
        congrArg (fun G : fixedObject F ⟶ (diagram F).obj k =>
          G.val) ((HomLimit.cone (diagram F)).w f)
      exact (Category.id_comp _).trans
        ((congrArg (fun G => G ≫ CarrierLimitLabelDiagram.projection F
          (limit.cone (F ⋙ forgetObjects)) k) h.symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun G => (HomLimit.projection (diagram F) j).val ≫ G)
              (CarrierLimitLabelDiagram.projection_naturality F (limit.cone (F ⋙
                forgetObjects)) f)).trans
                (Category.assoc _ _ _).symm))) }

end CategoryTheory.SimplicialEnrichment.CarrierLimit
