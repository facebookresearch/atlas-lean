/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelDiagram
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectColimits
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# A colimit cocone for simplicial categories

For a diagram `F : J ⥤ Carrier.{u}`, where the objects and morphisms of `J` lie in `Type u`, take
the colimit of its object-set diagram. Push each stage to this object set and take the colimit in
the category of simplicial categories labelled by that set. The resulting simplicial category and
enriched stage functors form a cocone over `F`.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.CarrierColimit
open FixedObjects

variable {J : Type u} [Category.{u} J] (F : J ⥤ Carrier.{u})

/--
The colimit cocone in `Type u` of the object-set diagram `F ⋙ forgetObjects`.
-/
def labelCocone : Cocone (F ⋙ forgetObjects) := colimit.cocone (F ⋙ forgetObjects)

/--
The diagram obtained by pushing each `F.obj j` along the object map of the colimit cocone.
-/
def stages : J ⥤ FixedObjects (labelCocone F).pt :=
  CarrierLabelDiagram.functor F (labelCocone F)

/--
The colimit of `stages F` in the category of simplicial categories labelled by `(labelCocone F).pt`.
-/
abbrev fixedObject : FixedObjects (labelCocone F).pt := DiagramPresentation.object (stages F)

/--
The simplicial category underlying the fixed-label colimit of `stages F`.
-/
abbrev object : Carrier.{u} := (fixedObject F).val

/--
The functor from `F.obj j` to the colimit, obtained by label pushforward followed by the fixed-label
colimit injection.
-/
def leg (j : J) : F.obj j ⟶ object F :=
  CarrierLabelDiagram.leg F (labelCocone F) j ≫ (DiagramPresentation.injection (stages F) j).val

/--
For `j : J` and `x : F.obj j`, the colimit leg sends `x` to the vertex labelled by its image in the
object-set colimit.
-/
theorem leg_obj (j : J) (x : F.obj j) :
    (leg F j).obj x = vertex (fixedObject F) (CarrierLabelDiagram.label F (labelCocone F) j x) :=
  map_vertex (DiagramPresentation.injection (stages F) j)
    (CarrierLabelDiagram.label F (labelCocone F) j x)

/--
For an indexing morphism `f : j ⟶ k`, the colimit legs satisfy `F.map f ≫ leg F k = leg F j`.
-/
theorem leg_naturality {j k : J} (f : j ⟶ k) : F.map f ≫ leg F k = leg F j := by
  have hi := congrArg
    (fun H : (stages F).obj j ⟶ fixedObject F => H.val)
    ((DiagramPresentation.cocone (stages F)).w f)
  change (CarrierLabelDiagram.map F (labelCocone F) f).val ≫
    (DiagramPresentation.injection (stages F) k).val =
      (DiagramPresentation.injection (stages F) j).val at hi
  change F.map f ≫ (CarrierLabelDiagram.leg F (labelCocone F) k ≫
      (DiagramPresentation.injection (stages F) k).val) =
    CarrierLabelDiagram.leg F (labelCocone F) j ≫
      (DiagramPresentation.injection (stages F) j).val
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun H => H ≫ (DiagramPresentation.injection (stages F) k).val)
      (CarrierLabelDiagram.leg_naturality F (labelCocone F) f).symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (fun H => CarrierLabelDiagram.leg F (labelCocone F) j ≫ H) hi)))

/--
The cocone over `F` whose point is `object F` and whose components are `leg F j`.
-/
def cocone : Cocone F where
  pt := object F
  ι := {
    app := leg F
    naturality _ _ f := (leg_naturality F f).trans (Category.comp_id _).symm }

end CategoryTheory.SimplicialEnrichment.CarrierColimit
