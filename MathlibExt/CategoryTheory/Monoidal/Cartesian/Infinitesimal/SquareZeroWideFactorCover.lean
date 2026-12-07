/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Gluing square-zero wide pullbacks along a factor cover

Two covering selections of factors give a pullback square of disk limits. The overlap
retains the base leg, so compatibility still requires equal bases when it has no factors.
-/

public section

open CategoryTheory Limits
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {B : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (L S : Set I)

local notation "a0" => (fun i : I ↦ map (f i))
local notation "aL" => (fun i : L ↦ map (f (Subtype.val i)))
local notation "aS" => (fun i : S ↦ map (f (Subtype.val i)))
local notation "aO" => (fun i : (L ∩ S : Set I) ↦ map (f (Subtype.val i)))
local notation "sel[" a "," b "," v "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun j ↦ WidePullback.π a (v j)) (fun j ↦ WidePullback.π_arrow a (v j))

local notation "toLeft" => sel[a0, aL, (Subtype.val : L → I)]
local notation "toRight" => sel[a0, aS, (Subtype.val : S → I)]
local notation "leftToBoth" =>
  sel[aL, aO, Set.inclusion (Set.inter_subset_left (s := L) (t := S))]
local notation "rightToBoth" =>
  sel[aS, aO, Set.inclusion (Set.inter_subset_right (s := L) (t := S))]

/-- For two subsets covering all factors, the actual wide disk limit is the pullback of
its two native selections over the selection of their intersection. The base disk is kept
in all four limits, including the overlap limit when the subsets are disjoint. -/
theorem isPullback_diskWidePullback_factorCover
    [HasWidePullback (firstOrderInfinitesimals B)
      (fun i : I ↦ firstOrderInfinitesimals (R i)) a0]
    [HasWidePullback (firstOrderInfinitesimals B)
      (fun i : L ↦ firstOrderInfinitesimals (R i.val)) aL]
    [HasWidePullback (firstOrderInfinitesimals B)
      (fun i : S ↦ firstOrderInfinitesimals (R i.val)) aS]
    [HasWidePullback (firstOrderInfinitesimals B)
      (fun i : (L ∩ S : Set I) ↦ firstOrderInfinitesimals (R i.val)) aO]
    (cover : ∀ i, i ∈ L ∨ i ∈ S) : IsPullback toLeft toRight leftToBoth rightToBoth := by
  classical
  have square : CommSq toLeft toRight leftToBoth rightToBoth := ⟨by
    apply WidePullback.hom_ext aO
    · intro i
      simp only [Category.assoc, WidePullback.lift_π]
    · simp only [Category.assoc, WidePullback.lift_base]⟩
  apply IsPullback.of_isLimit' square
  refine PullbackCone.isLimitAux' square.cone fun t ↦ ?_
  let b := t.fst ≫ WidePullback.base aL
  have hb : b = t.snd ≫ WidePullback.base aS := by
    have h := congrArg (fun g ↦ g ≫ WidePullback.base aO)
      t.condition
    simpa only [b, Category.assoc, WidePullback.lift_base] using h
  have overlap (i : I) (hl : i ∈ L) (hr : i ∈ S) :
      t.fst ≫ WidePullback.π aL ⟨i, hl⟩ =
        t.snd ≫ WidePullback.π aS ⟨i, hr⟩ := by
    let j : (L ∩ S : Set I) := ⟨i, hl, hr⟩
    have h := congrArg (fun g ↦ g ≫ WidePullback.π aO j)
      t.condition
    simpa only [j, Category.assoc, WidePullback.lift_π] using h
  let leg (i : I) : t.pt ⟶ firstOrderInfinitesimals (R i) :=
    if hl : i ∈ L then t.fst ≫ WidePullback.π aL ⟨i, hl⟩
    else t.snd ≫ WidePullback.π aS ⟨i, (cover i).resolve_left hl⟩
  have legLeft (i : L) : leg i.val = t.fst ≫ WidePullback.π aL i := by
    dsimp only [leg]
    rw [dite_eq_left i.property]
  have legRight (i : S) : leg i.val = t.snd ≫ WidePullback.π aS i := by
    dsimp only [leg]
    by_cases hi : i.val ∈ L
    · rw [dite_eq_left hi]
      exact overlap i.val hi i.property
    · rw [dite_eq_right hi]
  have over (i : I) : leg i ≫ map (f i) = b := by
    rcases cover i with hl | hr
    · rw [legLeft ⟨i, hl⟩, Category.assoc, WidePullback.π_arrow]
    · rw [legRight ⟨i, hr⟩, Category.assoc, WidePullback.π_arrow, ← hb]
  let glue := WidePullback.lift (arrows := a0) b leg over
  have facLeft : glue ≫ toLeft = t.fst := by
    apply WidePullback.hom_ext aL
    · intro i
      simpa only [glue, Category.assoc, WidePullback.lift_π] using legLeft i
    · simp only [glue, Category.assoc, WidePullback.lift_base, b]
  have facRight : glue ≫ toRight = t.snd := by
    apply WidePullback.hom_ext aS
    · intro i
      simpa only [glue, Category.assoc, WidePullback.lift_π] using legRight i
    · simpa only [glue, Category.assoc, WidePullback.lift_base] using hb
  refine ⟨glue, facLeft, facRight, ?_⟩
  intro g hgL hgR
  change g ≫ toLeft = t.fst at hgL
  change g ≫ toRight = t.snd at hgR
  apply WidePullback.hom_ext a0
  · intro i
    rcases cover i with hl | hr
    · have h := congrArg (fun m ↦ m ≫ WidePullback.π aL ⟨i, hl⟩) hgL
      simpa only [glue, Category.assoc, WidePullback.lift_π, legLeft ⟨i, hl⟩] using h
    · have h := congrArg (fun m ↦ m ≫ WidePullback.π aS ⟨i, hr⟩) hgR
      simpa only [glue, Category.assoc, WidePullback.lift_π, legRight ⟨i, hr⟩] using h
  · have h := congrArg (fun m ↦ m ≫ WidePullback.base aL) hgL
    simpa only [glue, b, Category.assoc, WidePullback.lift_base] using h

end CategoryTheory.firstOrderInfinitesimals
