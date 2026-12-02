/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelMaps

/-!
# Pushforward along an object function

For a simplicial category `C` and an arbitrary function `a : C → O`, its label pushforward is a
simplicial category labelled by `O`. The enriched inclusion has object function `a` and the
path-generator maps on Hom simplicial sets. Restriction projections commute with fixed-label
enriched functors.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.CarrierLabelExtension
open FixedObjects

private theorem restricted_val_map {A O : Type u} (a : A → O)
    {C D : FixedObjects O} (F : C ⟶ D) (s t : A) :
    (LabelRestriction.map a F).val.map s t = homMap F (a s) (a t) := by
  change 𝟙 (hom C (a s) (a t)) ≫ homMap F (a s) (a t) = homMap F (a s) (a t)
  exact Category.id_comp _

/--
For `a : A → O` and a fixed-label functor `F : C ⟶ D`, restriction along `a` followed by projection
to `D.val` equals projection to `C.val` followed by `F.val`.
-/
theorem restriction_projection {A O : Type u} (a : A → O)
    {C D : FixedObjects O} (F : C ⟶ D) :
    (LabelRestriction.map a F).val ≫
        CarrierReindexing.toTarget D.val (fun s => vertex D (a s)) =
      CarrierReindexing.toTarget C.val (fun s => vertex C (a s)) ≫ F.val := by
  refine EnrichedFunctor.ext SSet.{u} (fun s => ?_) ?_
  · change vertex D (a ((LabelRestriction.map a F).val.obj s)) = F.val.obj (vertex C (a s))
    exact (congrArg (fun t : A => vertex D (a t)) (LabelRestriction.map_obj a F s)).trans
      (map_vertex F (a s)).symm
  · intro s t
    let hb : hom D (a s) (a t) =
        (F.val.obj (vertex C (a s)) ⟶[SSet.{u}] F.val.obj (vertex C (a t))) := by
      rw [map_vertex F (a s), map_vertex F (a t)]
    change ((LabelRestriction.map a F).val.map s t ≫ 𝟙 (hom D (a s) (a t))) ≫ eqToHom hb =
      𝟙 (hom C (a s) (a t)) ≫ F.val.map (vertex C (a s)) (vertex C (a t))
    simp only [Category.id_comp]
    have hh : homMap F (a s) (a t) ≫ eqToHom hb =
        F.val.map (vertex C (a s)) (vertex C (a t)) := by
      unfold homMap
      rw [Category.assoc, eqToHom_trans]
      simp only [eqToHom_refl, Category.comp_id]
    exact (congrArg (fun k : hom C (a s) (a t) ⟶ hom D (a s) (a t) => k ≫ eqToHom hb)
      (restricted_val_map a F s t)).trans hh

variable {O : Type u}

/--
The simplicial category labelled by `O` obtained by pushing `C` forward along `a : C → O`.
-/
abbrev object (C : Carrier.{u}) (a : C → O) : FixedObjects O :=
  LabelPushforward.object a (CarrierReindexing.source C)

/--
The enriched functor from `C` to its pushforward along `a`, induced by the label-pushforward unit
and the reindexing projection.
-/
def inclusion (C : Carrier.{u}) (a : C → O) : C ⟶ (object C a).val :=
  (LabelPushforward.unit a (CarrierReindexing.source C)).val ≫
    CarrierReindexing.toTarget (object C a).val (fun s => vertex (object C a) (a s))

/--
For `x : C`, the inclusion sends `x` to the vertex of the pushforward labelled by `a x`.
-/
theorem inclusion_obj (C : Carrier.{u}) (a : C → O) (x : C) :
    (inclusion C a).obj x = vertex (object C a) (a x) := rfl

/--
For `x y : C`, the Hom map of the inclusion is the path-generator map `LabelPushforward.unitHom` for
`a`.
-/
theorem inclusion_map (C : Carrier.{u}) (a : C → O) (x y : C) :
    (inclusion C a).map x y = LabelPushforward.unitHom a (CarrierReindexing.source C) x y := by
  change (𝟙 (hom (CarrierReindexing.source C) x y) ≫
    LabelPushforward.unitHom a (CarrierReindexing.source C) x y) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end CategoryTheory.SimplicialEnrichment.CarrierLabelExtension
