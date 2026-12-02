/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLimitCone
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierReindexingNested
import MathlibExt.AlgebraicTopology.SimplicialCategory.LabelRestrictionProjection
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Universal maps into the enriched limit

Let `F : J ⥤ Carrier.{u}` be indexed by a small category. Assume that the object-set diagram has a
limit in `Type u` and that `SSet.{u}` has limits of shape `J`. Any enriched cone `s` determines a
function from `s.pt` to the compatible-label type. Restriction along this function and the
fixed-label Hom-limit property construct the enriched cone lift.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.CarrierLimit
open FixedObjects

variable {J : Type v} [SmallCategory J] (F : J ⥤ Carrier.{u})
variable [HasLimit (F ⋙ forgetObjects)]

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s`, the function from its object type to `labels F` induced by its object projection
maps.
-/
def coneLabel (s : Cone F) : s.pt → labels F :=
  limit.lift (F ⋙ forgetObjects) (forgetObjects.mapCone s)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s`, stage `j`, and object `x : s.pt`, projecting `coneLabel F s x` to stage `j` gives
`(s.π.app j).obj x`.
-/
theorem coneLabel_projection (s : Cone F) (j : J) (x : s.pt) :
    (limit.π (F ⋙ forgetObjects) j) (coneLabel F s x) = (s.π.app j).obj x :=
  ConcreteCategory.congr_hom (C := Type u) (limit.lift_π (forgetObjects.mapCone s) j) x

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s`, the label-restriction functor along `coneLabel F s`.
-/
abbrev restriction (s : Cone F) : FixedObjects (labels F) ⥤ FixedObjects (s.pt : Type u) :=
  LabelRestriction.functor (coneLabel F s)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s` and stage `j`, project the restricted stage enrichment to `F.obj j`.
-/
def restrictedProjection (s : Cone F) (j : J) :
    ((restriction F s).obj ((diagram F).obj j)).val ⟶ F.obj j :=
  LabelRestriction.projection (coneLabel F s) ((diagram F).obj j) ≫
    CarrierLimitLabelDiagram.projection F (limit.cone (F ⋙ forgetObjects)) j

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The restricted stage projection is the reindexing projection along the composite of `coneLabel F s`
with the object-limit projection.
-/
theorem restrictedProjection_original (s : Cone F) (j : J) :
    restrictedProjection F s j = CarrierReindexing.toTarget (F.obj j)
      (fun x => (limit.π (F ⋙ forgetObjects) j) (coneLabel F s x)) :=
  CarrierReindexing.nested_projection (F.obj j) (limit.π (F ⋙ forgetObjects) j) (coneLabel F s)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s` and `f : j ⟶ k`, the restricted stage projections commute with the diagram transition
map.
-/
theorem restrictedProjection_naturality (s : Cone F) {j k : J} (f : j ⟶ k) :
    ((restriction F s).map ((diagram F).map f)).val ≫ restrictedProjection F s k =
      restrictedProjection F s j ≫ F.map f :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun G => G ≫ CarrierLimitLabelDiagram.projection F
      (limit.cone (F ⋙ forgetObjects)) k)
        (LabelRestriction.projection_naturality (coneLabel F s) ((diagram F).map f))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun G => LabelRestriction.projection (coneLabel F s) ((diagram F).obj j) ≫ G)
          (CarrierLimitLabelDiagram.projection_naturality F (limit.cone (F ⋙
            forgetObjects)) f)).trans
            (Category.assoc _ _ _).symm)))

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s` and stage `j`, view its enriched leg as a fixed-label map to the restricted stage
enrichment.
-/
def fixedLeg (s : Cone F) (j : J) :
    CarrierReindexing.source s.pt ⟶ (restriction F s).obj ((diagram F).obj j) :=
  CarrierLabelReadback.map (CarrierReindexing.source s.pt)
    (fun x => (limit.π (F ⋙ forgetObjects) j) (coneLabel F s x))
      (s.π.app j) (fun x => (coneLabel_projection F s j x).symm)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The fixed-label cone leg followed by the restricted stage projection gives `s.π.app j`.
-/
theorem fixedLeg_fac (s : Cone F) (j : J) :
    (fixedLeg F s j).val ≫ restrictedProjection F s j = s.π.app j :=
  (congrArg (fun G => (fixedLeg F s j).val ≫ G) (restrictedProjection_original F s j)).trans
    (CarrierLabelReadback.map_fac (CarrierReindexing.source s.pt)
      (fun x => (limit.π (F ⋙ forgetObjects) j) (coneLabel F s x))
        (s.π.app j) (fun x => (coneLabel_projection F s j x).symm))

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The fixed-label cone induced by an enriched cone `s` after restriction along `coneLabel F s`.
-/
def fixedCone (s : Cone F) : Cone (diagram F ⋙ restriction F s) where
  pt := CarrierReindexing.source s.pt
  π := {
    app := fixedLeg F s
    naturality j k f := by
      apply CarrierLabelMaps.projection_injective
        (fun x => (limit.π (F ⋙ forgetObjects) k) (coneLabel F s x))
      let r := CarrierReindexing.toTarget (F.obj k)
        (fun x => (limit.π (F ⋙ forgetObjects) k) (coneLabel F s x))
      change (𝟙 (CarrierReindexing.source s.pt) ≫ fixedLeg F s k).val ≫ r =
        ((fixedLeg F s j).val ≫ ((restriction F s).map ((diagram F).map f)).val) ≫ r
      have left : (fixedLeg F s k).val ≫ r = s.π.app k :=
        CarrierLabelReadback.map_fac (CarrierReindexing.source s.pt)
          (fun x => (limit.π (F ⋙ forgetObjects) k) (coneLabel F s x))
            (s.π.app k) (fun x => (coneLabel_projection F s k x).symm)
      have right : ((fixedLeg F s j).val ≫ ((restriction F s).map ((diagram F).map f)).val) ≫ r =
          s.π.app k :=
        (congrArg (fun G => ((fixedLeg F s j).val ≫
          ((restriction F s).map ((diagram F).map f)).val) ≫ G)
            (restrictedProjection_original F s k).symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun G => (fixedLeg F s j).val ≫ G)
              (restrictedProjection_naturality F s f)).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (fun G => G ≫ F.map f) (fixedLeg_fac F s j)).trans (s.w f)))))
      exact (congrArg (fun G : CarrierReindexing.source s.pt ⟶ (restriction F s).obj
        ((diagram F).obj k) =>
        G.val ≫ r) (Category.id_comp (fixedLeg F s k))).trans (left.trans right.symm) }

variable [HasLimitsOfShape J SSet.{u}]

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The image of the Hom-limit cone under label restriction is a limit cone, since label restriction is
a right adjoint.
-/
def restrictedIsLimit (s : Cone F) :
    IsLimit ((restriction F s).mapCone (HomLimit.cone (diagram F))) := by
  let _ : PreservesLimitsOfSize.{v, v} (restriction F s) :=
    (LabelPushforward.adjunction (coneLabel F s)).rightAdjoint_preservesLimits
  exact isLimitOfPreserves (restriction F s) (HomLimit.isLimit (diagram F))

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s`, the fixed-label lift from `source s.pt` to the restricted limit enrichment.
-/
def fixedLift (s : Cone F) :
    CarrierReindexing.source s.pt ⟶ (restriction F s).obj (fixedObject F) :=
  (restrictedIsLimit F s).lift (fixedCone F s)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The fixed-label lift composed with each restricted Hom-limit projection gives the corresponding
fixed-label cone leg.
-/
theorem fixedLift_fac (s : Cone F) (j : J) :
    fixedLift F s ≫ (restriction F s).map (HomLimit.projection (diagram F) j) = fixedLeg F s j :=
  (restrictedIsLimit F s).fac (fixedCone F s) j

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
For a cone `s`, the enriched lift from `s.pt` to `object F`.
-/
def lift (s : Cone F) : s.pt ⟶ object F :=
  (fixedLift F s).val ≫ LabelRestriction.projection (coneLabel F s) (fixedObject F)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The object function of the enriched lift sends `x` to the vertex labelled by `coneLabel F s x`.
-/
theorem lift_obj (s : Cone F) (x : s.pt) :
    (lift F s).obj x = vertex (fixedObject F) (coneLabel F s x) :=
  congrArg (fun y => vertex (fixedObject F) (coneLabel F s y)) (map_vertex (fixedLift F s) x)

/--
Assume that `F ⋙ forgetObjects` has a limit in `Type u` and that `SSet.{u}` has limits of shape `J`.
The enriched lift composed with the stage-`j` projection gives `s.π.app j`.
-/
theorem lift_fac (s : Cone F) (j : J) : lift F s ≫ projection F j = s.π.app j := by
  have h := congrArg (fun G : CarrierReindexing.source s.pt ⟶ (restriction F s).obj
    ((diagram F).obj j) =>
    G.val ≫ restrictedProjection F s j) (fixedLift_fac F s j)
  have h' : lift F s ≫ projection F j =
      ((fixedLift F s).val ≫ ((restriction F s).map (HomLimit.projection (diagram F) j)).val) ≫
        restrictedProjection F s j := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun G => (fixedLift F s).val ≫ G)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun G => G ≫ CarrierLimitLabelDiagram.projection F
            (limit.cone (F ⋙ forgetObjects)) j)
              (LabelRestriction.projection_naturality (coneLabel F s) (HomLimit.projection
                (diagram F) j)).symm).trans
            (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm)
  exact h'.trans (h.trans (fixedLeg_fac F s j))

end CategoryTheory.SimplicialEnrichment.CarrierLimit
