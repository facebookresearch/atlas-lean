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
public import Mathlib.Logic.Relation

/-!
# Gluing square-zero disk blocks along selected edges

For each factor, its leg agrees along paths of blocks containing that factor. Thus limits
of the selected overlaps suffice to glue into the given total wide pullback over a common base.
-/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj AddMonObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type z} {B : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (blocks : K → Set I)

local notation "D" => firstOrderInfinitesimals
local notation "full" => (fun i : I ↦ map (f i))
local notation "leg[" fs "," U "]" => (fun i : U ↦ map (fs (Subtype.val i)))
local notation "W[" U "]" => widePullback (D B) (fun i : U ↦ D (R (Subtype.val i))) leg[f,U]
local notation "WL" => widePullback (D B) (fun i : I ↦ D (R i)) full
local notation "res[" a "," b "," e "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (e i)) (fun i ↦ WidePullback.π_arrow a (e i))
local notation "left[" U "," V "]" => Set.inclusion (Set.inter_subset_left (s := U) (t := V))
local notation "right[" U "," V "]" => Set.inclusion (Set.inter_subset_right (s := U) (t := V))
local notation "select[" U "]" => res[full, leg[f,U], (Subtype.val : U → I)]

variable
  [hBlock : ∀ a : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val))]
  {T : C} (points : ∀ a, T ⟶ widePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val)))
  (base : T ⟶ firstOrderInfinitesimals B)
  (overBase : ∀ a, points a ≫ WidePullback.base (fun i : blocks a ↦ map (f i.val)) = base)
  (cover : ∀ i : I, ∃ a, i ∈ blocks a)

private def chosenLeg (i : I) : T ⟶ D (R i) :=
  points (cover i).choose ≫
    WidePullback.π leg[f,blocks (cover i).choose] ⟨i, (cover i).choose_spec⟩

variable (edges : K → K → Prop)
  (overlap : ∀ a b, edges a b →
    HasWidePullback (firstOrderInfinitesimals B)
      (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
      (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val)))
  (connected : ∀ i : I, ∀ a b : {a : K // i ∈ blocks a},
    Relation.EqvGen (fun a b : {a : K // i ∈ blocks a} ↦ edges a.val b.val) a b)
  (agree : ∀ a b (e : edges a b),
    letI := overlap a b e
    points a ≫
      res[leg[f,blocks a],leg[f,(blocks a ∩ blocks b : Set I)],left[blocks a,blocks b]] =
      points b ≫
        res[leg[f,blocks b],leg[f,(blocks a ∩ blocks b : Set I)],right[blocks a,blocks b]])

include connected agree in
private theorem chosenLeg_eq (a : K) (i : blocks a) :
    chosenLeg f blocks points cover i.val = points a ≫ WidePullback.π leg[f,blocks a] i := by
  let get (b : {b : K // i.val ∈ blocks b}) :=
    points b.val ≫ WidePullback.π leg[f,blocks b.val] ⟨i.val, b.property⟩
  have chain : ∀ {b c : {b : K // i.val ∈ blocks b}},
      Relation.EqvGen (fun b c : {b : K // i.val ∈ blocks b} ↦ edges b.val c.val) b c →
      get b = get c := by
    intro b c path
    induction path with
    | rel b c e =>
      let := overlap b.val c.val e
      let j : (blocks b.val ∩ blocks c.val : Set I) := ⟨i.val, b.property, c.property⟩
      have h := congrArg (fun h : T ⟶ W[(blocks b.val ∩ blocks c.val : Set I)] ↦
        h ≫ WidePullback.π leg[f,(blocks b.val ∩ blocks c.val : Set I)] j) (agree b.val c.val e)
      simpa only [get, j, Category.assoc, WidePullback.lift_π] using h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact chain (connected i.val ⟨(cover i.val).choose, (cover i.val).choose_spec⟩ ⟨a, i.property⟩)

variable [HasWidePullback (firstOrderInfinitesimals B)
  (fun i : I ↦ firstOrderInfinitesimals (R i)) (fun i : I ↦ map (f i))]

private def glueSelected : T ⟶ WL :=
  WidePullback.lift (arrows := full) base (chosenLeg f blocks points cover) (fun i ↦ by
    simp only [chosenLeg, Category.assoc, WidePullback.π_arrow, overBase])

include overBase cover connected agree in
/-- Covering stage points of the wide square-zero disk blocks glue uniquely over the prescribed
base if they have that common base and agree on the selected overlaps. Each factor's containing
blocks must be connected by the selected edges within those blocks. No overlap limit or matching
equation is required at a nonedge. The glued point is the native wide lift, and its base remains
prescribed even when there are no factors or blocks. -/
theorem existsUnique_diskWide_of_selectedOverlapLimits :
    ∃! z : T ⟶ WL, z ≫ WidePullback.base full = base ∧
      ∀ a, z ≫ select[blocks a] = points a := by
  let z := glueSelected f blocks points base overBase cover
  refine ⟨z, ⟨WidePullback.lift_base _ _ _ _, ?_⟩, ?_⟩
  · intro a
    apply WidePullback.hom_ext leg[f,blocks a]
    · intro i
      simp only [Category.assoc, WidePullback.lift_π, z, glueSelected]
      exact chosenLeg_eq f blocks points cover edges overlap connected agree a i
    · simp only [Category.assoc, WidePullback.lift_base, z, glueSelected, overBase]
  · intro other h
    apply WidePullback.hom_ext full
    · intro i
      let a := (cover i).choose
      let j : blocks a := ⟨i, (cover i).choose_spec⟩
      have hπ := congrArg (fun m : T ⟶ W[blocks a] ↦ m ≫ WidePullback.π leg[f,blocks a] j) (h.2 a)
      simpa only [Category.assoc, WidePullback.lift_π, z, glueSelected, chosenLeg, a, j] using hπ
    · exact h.1.trans (WidePullback.lift_base _ _ _ _).symm

end CategoryTheory.firstOrderInfinitesimals
