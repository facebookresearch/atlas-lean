/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pushout of an attachment comparison after completing its selected cells

For a commuting square `a ≫ c = b ≫ d` and a map `t` out of the selected
attachment endpoint, the comparison from `pushout a b` to the larger endpoint
can be pushed out to the literal root `pushout b (a ≫ t)`. Its resulting
endpoint is `pushout c t`; the maps below retain both original pushout legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory Limits
namespace HomotopicalAlgebra.CompletedAttachmentCorner

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  {A B E Y D : C} (a : A ⟶ E) (b : A ⟶ B)
  (c : E ⟶ Y) (d : B ⟶ Y) (w : a ≫ c = b ≫ d) (t : E ⟶ D)

/-- The original selected-attachment comparison uses both unchanged square maps. -/
def corner : pushout a b ⟶ Y := pushout.desc c d w

/-- Completing the selected cells changes the root to the literal indicated pushout. -/
def oldToFront : pushout a b ⟶ pushout b (a ≫ t) :=
  pushout.desc (t ≫ pushout.inr b (a ≫ t)) (pushout.inl b (a ≫ t))
    ((Category.assoc _ _ _).symm.trans (pushout.condition (f := b) (g := a ≫ t)).symm)

include w in
private theorem step_compatibility :
    b ≫ (d ≫ pushout.inl c t) = (a ≫ t) ≫ pushout.inr c t := by
  calc
    _ = (b ≫ d) ≫ pushout.inl c t := (Category.assoc _ _ _).symm
    _ = (a ≫ c) ≫ pushout.inl c t := congrArg (fun q => q ≫ _) w.symm
    _ = a ≫ (c ≫ pushout.inl c t) := Category.assoc _ _ _
    _ = a ≫ (t ≫ pushout.inr c t) := congrArg (fun q => a ≫ q) (pushout.condition (f := c) (g := t))
    _ = _ := (Category.assoc _ _ _).symm

/-- The new step retains the larger attachment map and the completion leg. -/
def step : pushout b (a ≫ t) ⟶ pushout c t :=
  pushout.desc (d ≫ pushout.inl c t) (pushout.inr c t)
    (by exact step_compatibility a b c d w t)

private theorem corner_inl : pushout.inl a b ≫ corner a b c d w = c :=
  pushout.inl_desc _ _ _

private theorem corner_inr : pushout.inr a b ≫ corner a b c d w = d :=
  pushout.inr_desc _ _ _

private theorem oldToFront_inl :
    pushout.inl a b ≫ oldToFront a b t = t ≫ pushout.inr b (a ≫ t) :=
  pushout.inl_desc _ _ _

private theorem oldToFront_inr :
    pushout.inr a b ≫ oldToFront a b t = pushout.inl b (a ≫ t) :=
  pushout.inr_desc _ _ _

/-- The new root leg is the original larger attachment root followed by the endpoint inclusion. -/
theorem step_inl :
    pushout.inl b (a ≫ t) ≫ step a b c d w t = d ≫ pushout.inl c t :=
  pushout.inl_desc _ _ _

/-- The completion leg is unchanged by the new step. -/
theorem step_inr :
    pushout.inr b (a ≫ t) ≫ step a b c d w t = pushout.inr c t :=
  pushout.inr_desc _ _ _

private theorem square :
    corner a b c d w ≫ pushout.inl c t = oldToFront a b t ≫ step a b c d w t := by
  apply pushout.hom_ext
  · calc
      _ = c ≫ pushout.inl c t := by rw [← Category.assoc, corner_inl]
      _ = t ≫ pushout.inr c t := pushout.condition (f := c) (g := t)
      _ = t ≫ (pushout.inr b (a ≫ t) ≫ step a b c d w t) :=
        congrArg (fun q => t ≫ q) (step_inr a b c d w t).symm
      _ = (pushout.inl a b ≫ oldToFront a b t) ≫ step a b c d w t :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun q => q ≫ step a b c d w t) (oldToFront_inl a b t).symm)
      _ = _ := Category.assoc _ _ _
  · calc
      _ = d ≫ pushout.inl c t := by rw [← Category.assoc, corner_inr]
      _ = pushout.inl b (a ≫ t) ≫ step a b c d w t := (step_inl a b c d w t).symm
      _ = (pushout.inr a b ≫ oldToFront a b t) ≫ step a b c d w t :=
        congrArg (fun q => q ≫ step a b c d w t) (oldToFront_inr a b t).symm
      _ = _ := Category.assoc _ _ _

section UniversalProperty
variable {Z : C} (m : Y ⟶ Z) (n : pushout b (a ≫ t) ⟶ Z)
  (h : corner a b c d w ≫ m = oldToFront a b t ≫ n)

include h in
private theorem compatibility : c ≫ m = t ≫ (pushout.inr b (a ≫ t) ≫ n) := by
  calc
    _ = (pushout.inl a b ≫ corner a b c d w) ≫ m :=
      congrArg (fun q => q ≫ m) (corner_inl a b c d w).symm
    _ = pushout.inl a b ≫ (corner a b c d w ≫ m) := Category.assoc _ _ _
    _ = pushout.inl a b ≫ (oldToFront a b t ≫ n) := congrArg (fun q => _ ≫ q) h
    _ = (pushout.inl a b ≫ oldToFront a b t) ≫ n := (Category.assoc _ _ _).symm
    _ = (t ≫ pushout.inr b (a ≫ t)) ≫ n :=
      congrArg (fun q => q ≫ n) (oldToFront_inl a b t)
    _ = _ := Category.assoc _ _ _

/-- Compatible whole maps from the old and completed roots extend to the actual new endpoint. -/
def desc : pushout c t ⟶ Z :=
  pushout.desc m (pushout.inr b (a ≫ t) ≫ n) (by exact compatibility a b c d w t m n h)

private theorem desc_inl : pushout.inl c t ≫ desc a b c d w t m n h = m :=
  pushout.inl_desc _ _ _

private theorem desc_inr :
    pushout.inr c t ≫ desc a b c d w t m n h = pushout.inr b (a ≫ t) ≫ n :=
  pushout.inr_desc _ _ _

/-- The universal extension preserves the entire completed-root map. -/
theorem step_desc : step a b c d w t ≫ desc a b c d w t m n h = n := by
  apply pushout.hom_ext
  · have hd : d ≫ m = pushout.inl b (a ≫ t) ≫ n := by
      calc
        _ = (pushout.inr a b ≫ corner a b c d w) ≫ m :=
          congrArg (fun q => q ≫ m) (corner_inr a b c d w).symm
        _ = pushout.inr a b ≫ (corner a b c d w ≫ m) := Category.assoc _ _ _
        _ = pushout.inr a b ≫ (oldToFront a b t ≫ n) := congrArg (fun q => _ ≫ q) h
        _ = (pushout.inr a b ≫ oldToFront a b t) ≫ n := (Category.assoc _ _ _).symm
        _ = _ := congrArg (fun q => q ≫ n) (oldToFront_inr a b t)
    calc
      _ = (d ≫ pushout.inl c t) ≫ desc a b c d w t m n h := by
        rw [← Category.assoc, step_inl]
      _ = d ≫ (pushout.inl c t ≫ desc a b c d w t m n h) := Category.assoc _ _ _
      _ = d ≫ m := congrArg (fun q => d ≫ q) (desc_inl a b c d w t m n h)
      _ = _ := hd
  · rw [← Category.assoc, step_inr, desc_inr]

/-- Both original pushout legs determine the universal extension. -/
theorem desc_unique (q : pushout c t ⟶ Z) (hm : pushout.inl c t ≫ q = m)
    (hn : step a b c d w t ≫ q = n) : q = desc a b c d w t m n h := by
  apply pushout.hom_ext
  · exact hm.trans (desc_inl a b c d w t m n h).symm
  · calc
      _ = (pushout.inr b (a ≫ t) ≫ step a b c d w t) ≫ q :=
        congrArg (fun r => r ≫ q) (step_inr a b c d w t).symm
      _ = pushout.inr b (a ≫ t) ≫ (step a b c d w t ≫ q) := Category.assoc _ _ _
      _ = pushout.inr b (a ≫ t) ≫ n := congrArg (fun r => _ ≫ r) hn
      _ = _ := (desc_inr a b c d w t m n h).symm

end UniversalProperty

/-- Completing the selected cells is the pushout of the original attachment comparison. -/
theorem isPushout : IsPushout (corner a b c d w) (oldToFront a b t)
    (pushout.inl c t) (step a b c d w t) := by
  refine IsPushout.of_isColimit
    (c := PushoutCocone.mk (pushout.inl c t) (step a b c d w t)
      (square a b c d w t)) ?_
  refine PushoutCocone.IsColimit.mk (square a b c d w t)
    (fun s => desc a b c d w t s.inl s.inr s.condition) ?_ ?_ ?_
  · intro s
    exact desc_inl a b c d w t s.inl s.inr s.condition
  · intro s
    exact step_desc a b c d w t s.inl s.inr s.condition
  · intro s q hm hn
    exact desc_unique a b c d w t s.inl s.inr s.condition q hm hn

end HomotopicalAlgebra.CompletedAttachmentCorner
