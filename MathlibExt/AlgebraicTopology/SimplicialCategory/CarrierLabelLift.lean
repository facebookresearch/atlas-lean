/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelUniversalProperty
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelReadback

/-!
# Extending an enriched functor along object labels

Let `C` and `D` be simplicial categories, `a : C → O` and `b : O → D` arbitrary functions, and `F :
C ⟶ D` an enriched functor with `F.obj = b ∘ a`. Then `F` extends uniquely from the label
pushforward of `C` along `a` to `D`, subject to object function `b` and the extension equation.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.CarrierLabelLift
open FixedObjects CarrierLabelExtension CarrierLabelUniversalProperty

/--
For functions `a : A → O` and `b : O → D`, the two reindexing projections compose to the projection
along `b ∘ a`.
-/
theorem projection_comp {A O : Type u} (a : A → O) {D : Carrier.{u}} (b : O → D) :
    CarrierReindexing.toTarget (CarrierReindexing.object D b).val a ≫
      CarrierReindexing.toTarget D b = CarrierReindexing.toTarget D (fun x => b (a x)) := by
  refine EnrichedFunctor.ext SSet.{u}
    (F := CarrierReindexing.toTarget (CarrierReindexing.object D b).val a ≫
      CarrierReindexing.toTarget D b)
    (G := CarrierReindexing.toTarget D (fun x => b (a x))) (fun _ => rfl) ?_
  intro x y
  change (𝟙 (b (a x) ⟶[SSet.{u}] b (a y)) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp

variable (C : Carrier.{u}) {O : Type u} (a : C → O) {D : Carrier.{u}}
variable (b : O → D)

/--
For a fixed-label map `G` from the pushforward of `C` to `D` reindexed along `b`, projection of the
restricted unit composite equals `inclusion C a ≫ G.val ≫ CarrierReindexing.toTarget D b`.
-/
theorem unit_target_projection (G : object C a ⟶ CarrierReindexing.object D b) :
    (LabelPushforward.unit a (CarrierReindexing.source C) ≫ LabelRestriction.map a G).val ≫
      CarrierReindexing.toTarget D (fun x => b (a x)) =
        inclusion C a ≫ (G.val ≫ CarrierReindexing.toTarget D b) := by
  let U := LabelPushforward.unit a (CarrierReindexing.source C) ≫ LabelRestriction.map a G
  change U.val ≫ CarrierReindexing.toTarget D (fun x => b (a x)) = _
  exact (congrArg (fun k => U.val ≫ k) (projection_comp a b).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ CarrierReindexing.toTarget D b) (unit_projection C a G)).trans
        (Category.assoc _ _ _)))

variable (F : C ⟶ D) (h : F.obj = fun x => b (a x))

/--
Given `F.obj = b ∘ a`, the enriched functor `F` as a fixed-label map into the restriction of the
target along `a`.
-/
def fixedInput : CarrierReindexing.source C ⟶
    LabelRestriction.object a (CarrierReindexing.object D b) :=
  CarrierLabelMaps.ofObjectEquation (fun x => b (a x)) F h

/--
Given `F.obj = b ∘ a`, the fixed-label extension from the pushforward of `C` along `a` to `D`
reindexed along `b`.
-/
def fixedLift : object C a ⟶ CarrierReindexing.object D b :=
  LabelPushforward.desc a (CarrierReindexing.source C) (fixedInput C a b F h)

/--
Given `F.obj = b ∘ a`, the extension of `F` from the pushforward of `C` along `a` to `D`.
-/
def lift : (object C a).val ⟶ D :=
  (fixedLift C a b F h).val ≫ CarrierReindexing.toTarget D b

/--
Given `F.obj = b ∘ a`, the extension sends each label `x : O` to `b x`.
-/
theorem lift_obj (x : O) : (lift C a b F h).obj x = b x := by
  change b ((fixedLift C a b F h).val.obj x) = b x
  have hx := map_vertex (fixedLift C a b F h) x
  change (fixedLift C a b F h).val.obj x = x at hx
  exact congrArg b hx

/--
Given `F.obj = b ∘ a`, composing the pushforward inclusion with the extension gives `F`.
-/
theorem lift_fac : inclusion C a ≫ lift C a b F h = F := by
  have hu := congrArg
    (fun H : CarrierReindexing.source C ⟶ LabelRestriction.object a
      (CarrierReindexing.object D b) =>
      H.val ≫ CarrierReindexing.toTarget D (fun x => b (a x)))
    (LabelPushforward.unit_desc a (CarrierReindexing.source C) (fixedInput C a b F h))
  exact (unit_target_projection C a b (fixedLift C a b F h)).symm.trans
    (hu.trans (CarrierLabelMaps.ofObjectEquation_fac (fun x => b (a x)) F h))

/--
Given `F.obj = b ∘ a`, any enriched functor `H` with `H.obj = b` and `inclusion C a ≫ H = F` equals
the extension `lift C a b F h`.
-/
theorem lift_unique (H : (object C a).val ⟶ D) (hH : H.obj = b)
    (hF : inclusion C a ≫ H = F) : H = lift C a b F h := by
  let G : object C a ⟶ CarrierReindexing.object D b :=
    CarrierLabelReadback.map (object C a) b H (fun x => congrFun hH x)
  have hG : G.val ≫ CarrierReindexing.toTarget D b = H :=
    CarrierLabelReadback.map_fac (object C a) b H (fun x => congrFun hH x)
  have hu : LabelPushforward.unit a (CarrierReindexing.source C) ≫
      LabelRestriction.map a G = fixedInput C a b F h := by
    apply CarrierLabelMaps.projection_injective (fun x => b (a x))
    exact (unit_target_projection C a b G).trans
      ((congrArg (fun k => inclusion C a ≫ k) hG).trans
        (hF.trans (CarrierLabelMaps.ofObjectEquation_fac (fun x => b (a x)) F h).symm))
  have hg : G = fixedLift C a b F h :=
    LabelPushforward.desc_unique a (CarrierReindexing.source C) (fixedInput C a b F h) G hu
  exact hG.symm.trans
    (congrArg (fun k : object C a ⟶ CarrierReindexing.object D b =>
      k.val ≫ CarrierReindexing.toTarget D b) hg)

end CategoryTheory.SimplicialEnrichment.CarrierLabelLift
