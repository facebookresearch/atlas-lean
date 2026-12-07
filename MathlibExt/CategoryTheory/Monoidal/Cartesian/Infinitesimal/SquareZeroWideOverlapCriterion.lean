/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectedOverlap
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectedOverlap

/-!
# The exact fixed-base criterion for gluing along selected edges

A disconnected label obstructs gluing exactly when its disk fiber over the prescribed base
has more than one lift, assuming a lift at each label.
-/

public noncomputable section

open CategoryTheory Limits
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type z} {B T : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (blocks : K → Set I)
  [∀ a : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val))]
  [HasWidePullback (firstOrderInfinitesimals B)
    (fun i : I ↦ firstOrderInfinitesimals (R i)) (fun i : I ↦ map (f i))]
  (edges : K → K → Prop)
  (overlap : ∀ a b, edges a b → HasWidePullback (firstOrderInfinitesimals B)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
    (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val)))
  (base : T ⟶ firstOrderInfinitesimals B)
  (cover : ∀ i : I, ∃ a, i ∈ blocks a)

local notation "D" => firstOrderInfinitesimals
local notation "full" => (fun i : I ↦ map (f i))
local notation "leg[" fs "," S "]" => (fun i : S ↦ map (fs (Subtype.val i)))
local notation "W[" S "]" => widePullback (D B) (fun i : S ↦ D (R (Subtype.val i))) leg[f,S]
local notation "WL" => widePullback (D B) (fun i : I ↦ D (R i)) full
local notation "res[" a "," b "," e "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (e i)) (fun i ↦ WidePullback.π_arrow a (e i))
local notation "left[" S "," U "]" => Set.inclusion (Set.inter_subset_left (s := S) (t := U))
local notation "right[" S "," U "]" => Set.inclusion (Set.inter_subset_right (s := S) (t := U))
local notation "select[" S "]" => res[full,leg[f,S],(Subtype.val : S → I)]
local notation "Lift[" i "]" => {x : T ⟶ D (R i) // x ≫ map (f i) = base}
local notation "Occ[" i "]" => {a : K // i ∈ blocks a}
local notation "E[" i "]" =>
  Relation.EqvGen (fun a b : Occ[i] ↦ edges (Subtype.val a) (Subtype.val b))

include cover in
/-- At a fixed stage and base with a disk lift at each label, every family of covering block
points with the prescribed base and agreeing on the selected overlaps glues into the total
wide disk limit if and only if, at each label, its incident blocks are connected by selected
edges within those blocks or its disk fiber over the prescribed base is a subsingleton.
Only the given selected-edge overlap limits are used. -/
theorem diskWide_selectedOverlap_glues_iff (initial : ∀ i, Lift[i]) :
    (∀ (points : ∀ a, T ⟶ W[blocks a]),
      (∀ a, points a ≫ WidePullback.base leg[f,blocks a] = base) →
      (∀ a b (e : edges a b),
        letI := overlap a b e
        points a ≫
          res[leg[f,blocks a],leg[f,(blocks a ∩ blocks b : Set I)],left[blocks a,blocks b]] =
        points b ≫
          res[leg[f,blocks b],leg[f,(blocks a ∩ blocks b : Set I)],right[blocks a,blocks b]]) →
      ∃ q : T ⟶ WL, q ≫ WidePullback.base full = base ∧
        ∀ a, q ≫ select[blocks a] = points a) ↔
      ∀ i : I, (∀ a b : Occ[i], E[i] a b) ∨ Subsingleton Lift[i] := by
  classical
  constructor
  · intro glues i
    by_cases hc : ∀ a b : Occ[i], E[i] a b
    · exact Or.inl hc
    · right
      push Not at hc
      obtain ⟨a₀, b₀, gap⟩ := hc
      constructor
      intro x y
      let component (a : K) : Prop := ∃ h : i ∈ blocks a, E[i] a₀ ⟨a, h⟩
      let ls (a : K) (j : I) : Lift[j] :=
        if component a then Function.update initial i x j else Function.update initial i y j
      let points (a : K) : T ⟶ W[blocks a] := WidePullback.lift (arrows := leg[f,blocks a]) base
        (fun j ↦ (ls a j.val).val) (fun j ↦ (ls a j.val).property)
      have hb (a : K) : points a ≫ WidePullback.base leg[f,blocks a] = base :=
        WidePullback.lift_base _ _ _ _
      have hp (a : K) (j : blocks a) :
          points a ≫ WidePullback.π leg[f,blocks a] j = (ls a j.val).val :=
        WidePullback.lift_π _ _ _ _ j
      obtain ⟨q, _, hq⟩ := glues points hb (by
        intro a b e
        let := overlap a b e
        apply WidePullback.hom_ext leg[f,(blocks a ∩ blocks b : Set I)]
        · intro j
          simp only [Category.assoc, WidePullback.lift_π, hp]
          by_cases hj : j.val = i
          · have ha : i ∈ blocks a := hj ▸ j.property.1
            have hb' : i ∈ blocks b := hj ▸ j.property.2
            have step : E[i] ⟨a, ha⟩ ⟨b, hb'⟩ := .rel _ _ e
            have same : component a ↔ component b := by
              constructor
              · rintro ⟨_, h⟩; exact ⟨hb', .trans _ _ _ h step⟩
              · rintro ⟨_, h⟩; exact ⟨ha, .trans _ _ _ h (.symm _ _ step)⟩
            simp only [ls, same]
          · simp only [ls, Function.update_of_ne hj, ite_self]
        · simp only [Category.assoc, WidePullback.lift_base, hb])
      have ha : component a₀.val := ⟨a₀.property, .refl _⟩
      have hb' : ¬ component b₀.val := fun ⟨_, h⟩ ↦ gap h
      have read (a : Occ[i]) : q ≫ WidePullback.π full i = (ls a.val i).val := by
        let j : blocks a.val := ⟨i, a.property⟩
        have h := congrArg (fun z : T ⟶ W[blocks a.val] ↦ z ≫ WidePullback.π leg[f,blocks a.val] j)
          (hq a.val)
        simpa only [j, Category.assoc, WidePullback.lift_π, hp] using h
      apply Subtype.ext
      simpa only [ls, ite_eq_left ha, ite_eq_right hb', Function.update_self] using
        (read a₀).symm.trans (read b₀)
  · intro criterion points hb agree
    let q := glueSelected f blocks points base hb cover
    refine ⟨q, WidePullback.lift_base _ _ _ _, ?_⟩
    intro a
    apply WidePullback.hom_ext leg[f,blocks a]
    · intro j
      simp only [Category.assoc, WidePullback.lift_π, q, glueSelected]
      let atBlock (b : Occ[j.val]) :=
        points b.val ≫ WidePullback.π leg[f,blocks b.val] ⟨j.val, b.property⟩
      let start : Occ[j.val] := ⟨(cover j.val).choose, (cover j.val).choose_spec⟩
      let finish : Occ[j.val] := ⟨a, j.property⟩
      change atBlock start = atBlock finish
      rcases criterion j.val with connected | unique
      · have propagate {b c : Occ[j.val]} (path : E[j.val] b c) : atBlock b = atBlock c := by
          induction path with
          | rel b c e =>
            let := overlap b.val c.val e
            let k : (blocks b.val ∩ blocks c.val : Set I) := ⟨j.val, b.property, c.property⟩
            have h := congrArg (fun z : T ⟶ W[(blocks b.val ∩ blocks c.val : Set I)] ↦
              z ≫ WidePullback.π leg[f,(blocks b.val ∩ blocks c.val : Set I)] k)
              (agree b.val c.val e)
            simpa only [atBlock, k, Category.assoc, WidePullback.lift_π] using h
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        exact propagate (connected start finish)
      · let lifted (b : Occ[j.val]) : Lift[j.val] := ⟨atBlock b, by
          simp only [atBlock, Category.assoc, WidePullback.π_arrow, hb]⟩
        exact congrArg Subtype.val (unique.elim (lifted start) (lifted finish))
    · simp only [Category.assoc, WidePullback.lift_base, hb, q, glueSelected]

end CategoryTheory.firstOrderInfinitesimals
