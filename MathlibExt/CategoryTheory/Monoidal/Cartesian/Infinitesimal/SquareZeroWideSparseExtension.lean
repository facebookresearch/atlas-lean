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

/-! # Extension fibers of incomplete square-zero disk covers -/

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

local notation "Omitted" => {i : I // ¬ ∃ a, i ∈ blocks a}
private abbrev extensionChoices := ∀ i : Omitted, {y : T ⟶ D (R i.val) //
  y ≫ map (f i.val) = base}

local notation "Choices" => extensionChoices f blocks base

private def extensionLeg (choices : Choices) (i : I) : T ⟶ D (R i) := by
  classical
  exact if h : ∃ a, i ∈ blocks a then
    points h.choose ≫ WidePullback.π leg[f,blocks h.choose] ⟨i, h.choose_spec⟩
  else (choices ⟨i, h⟩).val

private theorem extensionLeg_omitted (choices : Choices) (i : Omitted) :
    extensionLeg f blocks points base choices i.val = (choices i).val := by
  classical
  unfold extensionLeg
  rw [dite_eq_right i.property]

variable [HasWidePullback (firstOrderInfinitesimals B)
  (fun i : I ↦ firstOrderInfinitesimals (R i)) (fun i : I ↦ map (f i))]

private def extensionLift (choices : Choices) : T ⟶ WL :=
  WidePullback.lift (arrows := full) base (extensionLeg f blocks points base choices) (fun i ↦ by
    classical
    unfold extensionLeg
    split
    · simp only [Category.assoc, WidePullback.π_arrow, overBase]
    · rename_i h
      exact (choices ⟨i, h⟩).property)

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
omit [HasWidePullback (D B) (fun i ↦ D (R i)) full] in
private theorem extensionLeg_in_block (choices : Choices) (a : K) (i : blocks a) :
    extensionLeg f blocks points base choices i.val =
      points a ≫ WidePullback.π leg[f,blocks a] i := by
  classical
  unfold extensionLeg
  split
  · rename_i covered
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
    exact chain (connected i.val ⟨covered.choose, covered.choose_spec⟩ ⟨a, i.property⟩)
  · rename_i h
    exact (h ⟨a, i.property⟩).elim

include overBase connected agree in
/-- Extensions in the original total wide disk pullback correspond to independent lifts of
the base on the omitted labels. On occurring labels the supplied block points determine
the projections by agreement along selected edges within each label. The inverse is the
native wide lift, with no preimage assumption on an omitted disk map. -/
def diskWideSparseExtensionFiberEquiv :
    {z : T ⟶ WL // z ≫ WidePullback.base full = base ∧
      ∀ a, z ≫ select[blocks a] = points a} ≃
      (∀ i : Omitted, {y : T ⟶ D (R i.val) // y ≫ map (f i.val) = base}) where
  toFun z i := ⟨z.val ≫ WidePullback.π full i.val, by
    rw [Category.assoc, WidePullback.π_arrow, z.property.1]⟩
  invFun choices := by
    let z := extensionLift f blocks points base overBase choices
    refine ⟨z, WidePullback.lift_base _ _ _ _, fun a ↦ ?_⟩
    apply WidePullback.hom_ext leg[f,blocks a]
    · intro i
      simp only [Category.assoc, WidePullback.lift_π, z, extensionLift]
      exact extensionLeg_in_block f blocks points base edges overlap connected agree choices a i
    · simp only [Category.assoc, WidePullback.lift_base, z, extensionLift, overBase]
  left_inv z := by
    apply Subtype.ext
    apply WidePullback.hom_ext full
    · intro i
      simp only [extensionLift, WidePullback.lift_π]
      by_cases h : ∃ a, i ∈ blocks a
      · obtain ⟨a, ha⟩ := h
        let j : blocks a := ⟨i, ha⟩
        have he := congrArg (fun g : T ⟶ W[blocks a] ↦ g ≫ WidePullback.π leg[f,blocks a] j)
          (z.property.2 a)
        have hr : z.val ≫ WidePullback.π full i = points a ≫ WidePullback.π leg[f,blocks a] j := by
          simpa only [Category.assoc, WidePullback.lift_π, j] using he
        exact (extensionLeg_in_block f blocks points base edges overlap connected agree _ a j).trans
          hr.symm
      · exact extensionLeg_omitted f blocks points base _ ⟨i, h⟩
    · exact (WidePullback.lift_base _ _ _ _).trans z.property.1.symm
  right_inv choices := by
    funext i
    apply Subtype.ext
    simp only [extensionLift, WidePullback.lift_π]
    exact extensionLeg_omitted f blocks points base choices i

end CategoryTheory.firstOrderInfinitesimals
