/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelUniversalProperty

/-!
# Pushing a diagram to a common object set

For a diagram `F : J ⥤ Carrier.{u}`, with indexing objects and morphisms in `Type u`, a cocone `s`
on its object-set diagram gives maps `F.obj j → s.pt`. Pushforward along these maps produces a
diagram in `FixedObjects s.pt`; the cocone equations determine its enriched transition maps.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.CarrierLabelDiagram
open FixedObjects

variable {J : Type u} [Category.{u} J] (F : J ⥤ Carrier.{u})
variable (s : Cocone (F ⋙ forgetObjects))

/--
For a stage `j`, the function `F.obj j → s.pt` given by the corresponding object-cocone leg.
-/
def label (j : J) : F.obj j → s.pt := s.ι.app j

/--
The simplicial category `F.obj j` pushed forward along its object-cocone map to a category labelled
by `s.pt`.
-/
abbrev object (j : J) : FixedObjects s.pt :=
  CarrierLabelExtension.object (F.obj j) (label F s j)

/--
The enriched functor from `F.obj j` to its label pushforward, with object function `label F s j`.
-/
def leg (j : J) : F.obj j ⟶ (object F s j).val :=
  CarrierLabelExtension.inclusion (F.obj j) (label F s j)

/--
For `f : j ⟶ k`, the composite of `F.map f` with the stage-`k` pushforward leg sends `x` to the
vertex labelled by `label F s j x`.
-/
theorem input_object_eq {j k : J} (f : j ⟶ k) :
    (F.map f ≫ leg F s k).obj = fun x => vertex (object F s k) (label F s j x) := by
  funext x
  have hx := ConcreteCategory.congr_hom (C := Type u) (s.w f) x
  change label F s k ((F.map f).obj x) = label F s j x at hx
  exact (CarrierLabelExtension.inclusion_obj (F.obj k) (label F s k) ((F.map f).obj x)).trans
    (congrArg (vertex (object F s k)) hx)

/--
For `f : j ⟶ k`, view `F.map f ≫ leg F s k` as a fixed-source map to the stage-`k` enrichment
restricted along `label F s j`.
-/
def input {j k : J} (f : j ⟶ k) : CarrierReindexing.source (F.obj j) ⟶
    LabelRestriction.object (label F s j) (object F s k) :=
  CarrierLabelMaps.ofObjectEquation (fun x => vertex (object F s k) (label F s j x))
    (F.map f ≫ leg F s k) (input_object_eq F s f)

/--
For `f : j ⟶ k`, extend its fixed-source map to an enriched map between the two stage pushforwards
on `s.pt`.
-/
def map {j k : J} (f : j ⟶ k) : object F s j ⟶ object F s k :=
  LabelPushforward.desc (label F s j) (CarrierReindexing.source (F.obj j)) (input F s f)

/--
For `f : j ⟶ k`, the pushforward transition map satisfies `leg F s j ≫ (map F s f).val = F.map f ≫
leg F s k`.
-/
theorem leg_naturality {j k : J} (f : j ⟶ k) :
    leg F s j ≫ (map F s f).val = F.map f ≫ leg F s k :=
  (CarrierLabelUniversalProperty.desc_fac (F.obj j) (label F s j) (input F s f)).trans
    (CarrierLabelMaps.ofObjectEquation_fac
      (fun x => vertex (object F s k) (label F s j x))
      (F.map f ≫ leg F s k) (input_object_eq F s f))

/--
The diagram in `FixedObjects s.pt` induced by the object cocone `s`.
-/
def functor : J ⥤ FixedObjects s.pt where
  obj := object F s
  map := map F s
  map_id j := by
    apply CarrierLabelUniversalProperty.precomposition_injective (F.obj j) (label F s j)
    change leg F s j ≫ (map F s (𝟙 j)).val = leg F s j ≫ 𝟙 (object F s j).val
    exact (leg_naturality F s (𝟙 j)).trans
      ((congrArg (fun k => k ≫ leg F s j) (F.map_id j)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp {j k l} f g := by
    apply CarrierLabelUniversalProperty.precomposition_injective (F.obj j) (label F s j)
    change leg F s j ≫ (map F s (f ≫ g)).val =
      leg F s j ≫ ((map F s f).val ≫ (map F s g).val)
    have hl := (leg_naturality F s (f ≫ g)).trans
      (congrArg (fun h => h ≫ leg F s l) (F.map_comp f g))
    have hr : leg F s j ≫ ((map F s f).val ≫ (map F s g).val) =
        (F.map f ≫ F.map g) ≫ leg F s l :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun h => h ≫ (map F s g).val) (leg_naturality F s f)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (fun h => F.map f ≫ h) (leg_naturality F s g)).trans
              (Category.assoc _ _ _).symm)))
    exact hl.trans hr.symm

end CategoryTheory.SimplicialEnrichment.CarrierLabelDiagram
