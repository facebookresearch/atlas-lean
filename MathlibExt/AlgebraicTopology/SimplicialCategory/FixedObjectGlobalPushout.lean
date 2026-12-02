/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelReadback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Fixed-label pushouts in simplicial categories

A pushout square in `FixedObjects O`, for `O : Type u`, gives a pushout square in the category of
simplicial categories with varying objects. An enriched pushout cocone has a common function on
labels; reindex its target along this function and apply the fixed-label pushout universal property
to construct the unique enriched factorization.
-/

noncomputable section
universe u
open CategoryTheory Limits

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.GlobalPushout
variable {O : Type u} {A B C P : FixedObjects O}
  {f : A ⟶ B} {g : A ⟶ C} {j : B ⟶ P} {k : C ⟶ P}
  (sq : IsPushout f g j k)

include sq in
/--
A pushout square `sq : IsPushout f g j k` in `FixedObjects O` satisfies the enriched carrier
equation `f.val ≫ j.val = g.val ≫ k.val`.
-/
theorem condition : f.val ≫ j.val = g.val ≫ k.val :=
  congrArg (fun h : A ⟶ P => h.val) sq.w

/--
For a pushout square `sq` in `FixedObjects O`, its enriched pushout cocone with legs `j.val` and
`k.val`.
-/
def cocone : PushoutCocone f.val g.val := PushoutCocone.mk j.val k.val (condition sq)

variable (s : PushoutCocone f.val g.val)

/--
For an enriched pushout cocone `s` over `f.val` and `g.val`, the common target object assigned to a
label `o : O`, defined by its left leg.
-/
def labels (o : O) : s.pt := s.inl.obj (vertex B o)

/--
For an enriched pushout cocone `s` and label `o : O`, the right leg sends `vertex C o` to `labels s
o`.
-/
theorem right_labels (o : O) : s.inr.obj (vertex C o) = labels s o := by
  have ho := congrArg (fun h : A.val ⟶ s.pt => h.obj (vertex A o)) s.condition
  change s.inl.obj (f.val.obj (vertex A o)) = s.inr.obj (g.val.obj (vertex A o)) at ho
  exact (congrArg s.inr.obj (map_vertex g o)).symm.trans
    (ho.symm.trans (congrArg s.inl.obj (map_vertex f o)))

/--
For an enriched pushout cocone `s`, its left leg as a fixed-label map to the target enrichment
reindexed along `labels s`.
-/
def left : B ⟶ CarrierReindexing.object s.pt (labels s) :=
  CarrierLabelReadback.map B (labels s) s.inl (fun _o => rfl)

/--
For an enriched pushout cocone `s`, its right leg as a fixed-label map to the target enrichment
reindexed along `labels s`.
-/
def right : C ⟶ CarrierReindexing.object s.pt (labels s) :=
  CarrierLabelReadback.map C (labels s) s.inr (right_labels s)

/--
Projecting the fixed-label left leg of an enriched pushout cocone `s` to its target gives `s.inl`.
-/
theorem left_fac : (left s).val ≫ CarrierReindexing.toTarget s.pt (labels s) = s.inl :=
  CarrierLabelReadback.map_fac B (labels s) s.inl (fun _o => rfl)

/--
Projecting the fixed-label right leg of an enriched pushout cocone `s` to its target gives `s.inr`.
-/
theorem right_fac : (right s).val ≫ CarrierReindexing.toTarget s.pt (labels s) = s.inr :=
  CarrierLabelReadback.map_fac C (labels s) s.inr (right_labels s)

/--
For an enriched pushout cocone `s`, its lifted fixed-label legs satisfy `f ≫ left s = g ≫ right s`.
-/
theorem fixed_condition : f ≫ left s = g ≫ right s := by
  apply CarrierLabelMaps.projection_injective (labels s)
  change (f.val ≫ (left s).val) ≫ CarrierReindexing.toTarget s.pt (labels s) =
    (g.val ≫ (right s).val) ≫ CarrierReindexing.toTarget s.pt (labels s)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun h => f.val ≫ h) (left_fac s)).trans
      (s.condition.trans ((congrArg (fun h => g.val ≫ h) (right_fac s).symm).trans
        (Category.assoc _ _ _).symm)))

/--
For a fixed-label pushout square `sq` and enriched cocone `s`, the universal map from `P` to the
target reindexed along `labels s`.
-/
def fixedDesc : P ⟶ CarrierReindexing.object s.pt (labels s) :=
  sq.desc (left s) (right s) (fixed_condition s)

/--
For a fixed-label pushout square `sq` and enriched cocone `s`, the induced enriched functor from
`P.val` to `s.pt`.
-/
def desc : P.val ⟶ s.pt := (fixedDesc sq s).val ≫ CarrierReindexing.toTarget s.pt (labels s)

/--
For a fixed-label pushout square `sq` and enriched cocone `s`, the universal enriched map satisfies
`j.val ≫ desc sq s = s.inl`.
-/
theorem desc_left : j.val ≫ desc sq s = s.inl := by
  have h : j.val ≫ (fixedDesc sq s).val = (left s).val :=
    congrArg (fun h : B ⟶ CarrierReindexing.object s.pt (labels s) => h.val)
      (sq.inl_desc (left s) (right s) (fixed_condition s))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ CarrierReindexing.toTarget s.pt (labels s)) h).trans (left_fac s))

/--
For a fixed-label pushout square `sq` and enriched cocone `s`, the universal enriched map satisfies
`k.val ≫ desc sq s = s.inr`.
-/
theorem desc_right : k.val ≫ desc sq s = s.inr := by
  have h : k.val ≫ (fixedDesc sq s).val = (right s).val :=
    congrArg (fun h : C ⟶ CarrierReindexing.object s.pt (labels s) => h.val)
      (sq.inr_desc (left s) (right s) (fixed_condition s))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ CarrierReindexing.toTarget s.pt (labels s)) h).trans (right_fac s))

/--
If `H : P.val ⟶ s.pt` satisfies `j.val ≫ H = s.inl`, then `H` sends each vertex labelled by `o` to
`labels s o`.
-/
theorem desc_labels (H : P.val ⟶ s.pt) (hH : j.val ≫ H = s.inl) (o : O) :
    H.obj (vertex P o) = labels s o := by
  have ho := congrArg (fun h : B.val ⟶ s.pt => h.obj (vertex B o)) hH
  change H.obj (j.val.obj (vertex B o)) = s.inl.obj (vertex B o) at ho
  exact (congrArg H.obj (map_vertex j o)).symm.trans ho

/--
For a fixed-label pushout square `sq`, any enriched map `H` satisfying both pushout cocone
factorization equations equals `desc sq s`.
-/
theorem desc_unique (H : P.val ⟶ s.pt) (hF : j.val ≫ H = s.inl) (hG : k.val ≫ H = s.inr) :
    H = desc sq s := by
  let Q : P ⟶ CarrierReindexing.object s.pt (labels s) :=
    CarrierLabelReadback.map P (labels s) H (desc_labels s H hF)
  have hQ : Q.val ≫ CarrierReindexing.toTarget s.pt (labels s) = H :=
    CarrierLabelReadback.map_fac P (labels s) H (desc_labels s H hF)
  have hQF : j ≫ Q = left s := by
    apply CarrierLabelMaps.projection_injective (labels s)
    change (j.val ≫ Q.val) ≫ CarrierReindexing.toTarget s.pt (labels s) =
      (left s).val ≫ CarrierReindexing.toTarget s.pt (labels s)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun h => j.val ≫ h) hQ).trans (hF.trans (left_fac s).symm))
  have hQG : k ≫ Q = right s := by
    apply CarrierLabelMaps.projection_injective (labels s)
    change (k.val ≫ Q.val) ≫ CarrierReindexing.toTarget s.pt (labels s) =
      (right s).val ≫ CarrierReindexing.toTarget s.pt (labels s)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun h => k.val ≫ h) hQ).trans (hG.trans (right_fac s).symm))
  have he : Q = fixedDesc sq s :=
    sq.hom_ext (hQF.trans (sq.inl_desc (left s) (right s) (fixed_condition s)).symm)
      (hQG.trans (sq.inr_desc (left s) (right s) (fixed_condition s)).symm)
  exact hQ.symm.trans (congrArg (fun h : P ⟶ CarrierReindexing.object s.pt (labels s) =>
    h.val ≫ CarrierReindexing.toTarget s.pt (labels s)) he)

/--
The image cocone of a fixed-label pushout square `sq` is colimiting in the category of simplicial
categories.
-/
def isColimit : IsColimit (cocone sq) :=
  PushoutCocone.IsColimit.mk (condition sq) (desc sq) (desc_left sq) (desc_right sq)
    (desc_unique sq)

include sq in
/--
A pushout square in `FixedObjects O` remains a pushout square after forgetting the fixed labels.
-/
theorem isPushout : IsPushout f.val g.val j.val k.val := IsPushout.of_isColimit (isColimit sq)

end CategoryTheory.SimplicialEnrichment.FixedObjects.GlobalPushout
