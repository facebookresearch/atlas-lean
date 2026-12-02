/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelReadback

/-!
# Reindexing a diagram on compatible object labels

For a small-category-indexed diagram `F : J ⥤ Carrier.{u}` and an object-set cone `s`, reindex every
stage enrichment along its cone leg `s.pt → F.obj j`. The cone equations make the diagram maps into
fixed-label maps on `s.pt`; the projections to the stages commute with these maps.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.CarrierLimitLabelDiagram
open FixedObjects

variable {J : Type v} [SmallCategory J] (F : J ⥤ Carrier.{u})
variable (s : Cone (F ⋙ forgetObjects))

/--
For an object-set cone `s` and stage `j`, the function `s.pt → F.obj j` given by its cone leg.
-/
def label (j : J) : s.pt → F.obj j := s.π.app j

/--
The enrichment of stage `j` reindexed along `label F s j` to a category labelled by `s.pt`.
-/
abbrev object (j : J) : FixedObjects s.pt :=
  CarrierReindexing.object (F.obj j) (label F s j)

/--
The enriched projection from the reindexed stage to `F.obj j`, with object function `label F s j`
and identity Hom maps.
-/
def projection (j : J) : (object F s j).val ⟶ F.obj j :=
  CarrierReindexing.toTarget (F.obj j) (label F s j)

/--
For an indexing morphism `f : j ⟶ k` and label `x : s.pt`, projecting to stage `j` and applying
`F.map f` sends the vertex labelled by `x` to `label F s k x`.
-/
theorem input_object_eq {j k : J} (f : j ⟶ k) (x : s.pt) :
    (projection F s j ≫ F.map f).obj (vertex (object F s j) x) = label F s k x := by
  exact ConcreteCategory.congr_hom (C := Type u) (s.w f) x

/--
For an indexing morphism `f : j ⟶ k`, the fixed-label map between the stages reindexed on `s.pt`.
-/
def map {j k : J} (f : j ⟶ k) : object F s j ⟶ object F s k :=
  CarrierLabelReadback.map (object F s j) (label F s k)
    (projection F s j ≫ F.map f) (input_object_eq F s f)

/--
For `f : j ⟶ k`, the reindexed transition map followed by the stage-`k` projection equals the
stage-`j` projection followed by `F.map f`.
-/
theorem projection_naturality {j k : J} (f : j ⟶ k) :
    (map F s f).val ≫ projection F s k = projection F s j ≫ F.map f :=
  CarrierLabelReadback.map_fac (object F s j) (label F s k)
    (projection F s j ≫ F.map f) (input_object_eq F s f)

/--
For `f : j ⟶ k` and labels `x` and `y`, the reindexed Hom map is the Hom map of `F.map f`
transported by the two cone-induced endpoint equalities.
-/
theorem homMap_map {j k : J} (f : j ⟶ k) (x y : s.pt) :
    homMap (map F s f) x y =
      (F.map f).map (label F s j x) (label F s j y) ≫
        eqToHom (congrArg₂ (fun a b : F.obj k => a ⟶[SSet.{u}] b)
          (input_object_eq F s f x) (input_object_eq F s f y)) := by
  exact (CarrierLabelReadback.homMap_map (object F s j) (label F s k)
    (projection F s j ≫ F.map f) (input_object_eq F s f) x y).trans (by
      change (𝟙 _ ≫ (F.map f).map (label F s j x) (label F s j y)) ≫ eqToHom _ = _
      exact congrArg (fun G => G ≫ eqToHom
        (congrArg₂ (fun a b : F.obj k => a ⟶[SSet.{u}] b)
          (input_object_eq F s f x) (input_object_eq F s f y)))
        (Category.id_comp ((F.map f).map (label F s j x) (label F s j y))))

/--
The diagram of fixed-label simplicial categories on `s.pt` obtained from the object-set cone `s`.
-/
def functor : J ⥤ FixedObjects s.pt where
  obj := object F s
  map := map F s
  map_id j := by
    apply CarrierLabelMaps.projection_injective (label F s j)
    change (map F s (𝟙 j)).val ≫ projection F s j = 𝟙 (object F s j).val ≫ projection F s j
    exact (projection_naturality F s (𝟙 j)).trans
      ((congrArg (fun G => projection F s j ≫ G) (F.map_id j)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  map_comp {j k l} f g := by
    apply CarrierLabelMaps.projection_injective (label F s l)
    change (map F s (f ≫ g)).val ≫ projection F s l =
      ((map F s f).val ≫ (map F s g).val) ≫ projection F s l
    have hleft := (projection_naturality F s (f ≫ g)).trans
      (congrArg (fun G => projection F s j ≫ G) (F.map_comp f g))
    have hright : ((map F s f).val ≫ (map F s g).val) ≫ projection F s l =
        projection F s j ≫ (F.map f ≫ F.map g) :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun G => (map F s f).val ≫ G) (projection_naturality F s g)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun G => G ≫ F.map g) (projection_naturality F s f)).trans
              (Category.assoc _ _ _))))
    exact hleft.trans hright.symm

end CategoryTheory.SimplicialEnrichment.CarrierLimitLabelDiagram
