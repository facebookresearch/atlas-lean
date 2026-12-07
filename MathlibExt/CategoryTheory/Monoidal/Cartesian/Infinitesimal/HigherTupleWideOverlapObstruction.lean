/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection
public import Mathlib.Logic.Relation

/-! # A disconnected label can obstruct gluing along sparse overlaps -/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w x

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type x} {T : C} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  (f : ∀ i, A i ⟶ B) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  (blocks : K → Set I)
  (piece : ∀ a, WidePullbackCone (fun i : blocks a ↦ map k n (f i)))
  (overlap : ∀ a b, WidePullbackCone (fun i : (blocks a ∩ blocks b : Set I) ↦ map k n (f i)))
  (hp : ∀ a, IsLimit (piece a)) (ho : ∀ a b, IsLimit (overlap a b))
  (s : WidePullbackCone (fun i ↦ map k n (f i)))

local notation "leftMap(" a "," b ")" => widePullbackTupleFactorMap (fun i : blocks a ↦ f i)
  (fun i : (blocks a ∩ blocks b : Set I) ↦
    Subtype.mk (Subtype.val i) (And.left (Subtype.property i)))
    k n (piece a) (overlap a b) (ho a b)
local notation "rightMap(" a "," b ")" => widePullbackTupleFactorMap (fun i : blocks b ↦ f i)
  (fun i : (blocks a ∩ blocks b : Set I) ↦
    Subtype.mk (Subtype.val i) (And.right (Subtype.property i)))
    k n (piece b) (overlap a b) (ho a b)

/-- If two blocks containing a label are disconnected within that label's selected-edge graph,
two distinct factor lifts of the common base give sparse compatible block points that do not
glue. The supplied lifts at all other labels are kept fixed. -/
theorem exists_nongluing_of_disconnected_label (edges : K → K → Prop) (label : I)
    (a₀ b₀ : {a : K // label ∈ blocks a})
    (gap : ¬ Relation.EqvGen (fun a b : {a : K // label ∈ blocks a} ↦ edges a.val b.val) a₀ b₀)
    (base : T ⟶ higherInfinitesimalsTuple B.X k n)
    (lifts : ∀ i, T ⟶ higherInfinitesimalsTuple (A i).X k n)
    (hlifts : ∀ i, lifts i ≫ map k n (f i) = base)
    (other : T ⟶ higherInfinitesimalsTuple (A label).X k n)
    (hother : other ≫ map k n (f label) = base) (hne : other ≠ lifts label) :
    ∃ points : ∀ a, T ⟶ (piece a).pt,
      (∀ a, points a ≫ (piece a).base = base) ∧
      (∀ a b, edges a b → points a ≫ leftMap(a,b) = points b ≫ rightMap(a,b)) ∧
      ¬ ∃ z : T ⟶ s.pt, ∀ a,
        z ≫ widePullbackTupleFactorMap f (fun i : blocks a ↦ i.val) k n s (piece a) (hp a) =
          points a := by
  classical
  let component (a : K) : Prop := ∃ h : label ∈ blocks a,
    Relation.EqvGen (fun c d : {c : K // label ∈ blocks c} ↦ edges c.val d.val) a₀ ⟨a, h⟩
  let changed := Function.update lifts label other
  have changed_base (i : I) : changed i ≫ map k n (f i) = base := by
    by_cases hi : i = label
    · subst i
      simpa only [changed, Function.update_self] using hother
    · simpa only [changed, Function.update_of_ne hi] using hlifts i
  let leg (a : K) (i : I) := if component a then changed i else lifts i
  have leg_base (a : K) (i : blocks a) : leg a i.val ≫ map k n (f i) = base := by
    unfold leg
    split
    · exact changed_base i.val
    · exact hlifts i.val
  let points (a : K) := WidePullbackCone.IsLimit.lift (hp a) base
    (fun i ↦ leg a i.val) (leg_base a)
  have points_base (a : K) : points a ≫ (piece a).base = base :=
    WidePullbackCone.IsLimit.lift_base (hp a) _ _ _
  have points_leg (a : K) (i : blocks a) : points a ≫ (piece a).π i = leg a i.val :=
    WidePullbackCone.IsLimit.lift_π (hp a) _ _ _ i
  refine ⟨points, points_base, ?_, ?_⟩
  · intro a b hab
    apply WidePullbackCone.IsLimit.hom_ext (ho a b)
    · simp only [Category.assoc, widePullbackTupleFactorMap_base, points_base]
    · intro i
      simp only [Category.assoc, widePullbackTupleFactorMap_π, points_leg]
      by_cases hi : i.val = label
      · have ha : label ∈ blocks a := hi ▸ i.property.1
        have hb : label ∈ blocks b := hi ▸ i.property.2
        have hab' : Relation.EqvGen (fun c d : {c : K // label ∈ blocks c} ↦ edges c.val d.val)
            ⟨a, ha⟩ ⟨b, hb⟩ := .rel _ _ hab
        have hc : component a ↔ component b := by
          constructor
          · rintro ⟨_, h⟩; exact ⟨hb, .trans _ _ _ h hab'⟩
          · rintro ⟨_, h⟩; exact ⟨ha, .trans _ _ _ h (.symm _ _ hab')⟩
        simp only [leg, hc]
      · simp only [leg, changed, Function.update_of_ne hi, ite_self]
  · rintro ⟨z, hz⟩
    have ha : component a₀.val := ⟨a₀.property, .refl _⟩
    have hb : ¬ component b₀.val := fun ⟨_, h⟩ ↦ gap h
    have read (a : {a : K // label ∈ blocks a}) : z ≫ s.π label = leg a.val label := by
      let i : blocks a.val := ⟨label, a.property⟩
      have h := congrArg (fun g : T ⟶ (piece a.val).pt ↦ g ≫ (piece a.val).π i) (hz a.val)
      simpa only [i, Category.assoc, widePullbackTupleFactorMap_π, points_leg] using h
    apply hne
    simpa [leg, ha, hb, changed] using (read a₀).symm.trans (read b₀)

end CategoryTheory.higherInfinitesimalsTuple
