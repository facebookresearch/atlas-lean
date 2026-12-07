/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRefinementComp
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorRefinement
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-!
Three-factor blocks are restricted first to pairs, then to singletons. The final family
retains factor `1` twice and omits factor `3`; no gluing is involved in the readings.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackRefinementCompTests

open HigherTupleWidePullbackFactorFamilyTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev I := Fin 4
private abbrev F := ringArrows I
private def old (a : I) : Set I := {i | i ≠ a}
private def firstLabel (a : Bool) : I := if a then 1 else 0
private def mid (a : Bool) : Set I := {i | i = firstLabel a ∨ i = 2}
private def parent (a : Bool) : I := if a then 0 else 1
private def child : Fin 4 → Bool := ![true, false, false, true]
private def label : Fin 4 → I := ![1, 2, 0, 1]
private def fine (j : Fin 4) : Set I := {i | i = label j}

private lemma sub (a : Bool) : mid a ⊆ old (parent a) := by
  intro i hi
  change i = firstLabel a ∨ i = 2 at hi
  change i ≠ parent a
  rcases hi with hi | hi <;> subst i <;> cases a <;> decide

private lemma sub' (j : Fin 4) : fine j ⊆ mid (child j) := by
  have h : ∀ l, label l = firstLabel (child l) ∨ label l = 2 := by decide
  intro i hi
  change i = label j at hi
  subst i
  exact h j

private abbrev pieces {K : Type} (blocks : K → Set I) (a : K) := cone (blocks a)
private abbrev pieceLimits {K : Type} (blocks : K → Set I) (a : K) := limiting (blocks a)
private abbrev overlaps {K : Type} (blocks : K → Set I) (a b : K) := cone ↥(blocks a ∩ blocks b)
private abbrev overlapLimits {K : Type} (blocks : K → Set I) (a b : K) :=
  limiting ↥(blocks a ∩ blocks b)

private def valueLabel : I → Fin 3 := ![0, 1, 2, 0]
private abbrev oldLabels (a : I) (i : old a) : Fin 3 := valueLabel i.val
private abbrev oldInput (a : I) := input (oldLabels a) false
private abbrev leftIncl (a b : I) (i : (old a ∩ old b : Set I)) : old a := ⟨i, i.property.1⟩
private abbrev rightIncl (a b : I) (i : (old a ∩ old b : Set I)) : old b := ⟨i, i.property.2⟩

private def datum : WideTupleFactorFamilyData F 2 2 old (pieces old) (overlaps old)
    (overlapLimits old) T where
  base := basePoint
  point := oldInput
  point_base a := input_base (oldLabels a) false
  point_overlap a b := by
    change oldInput a ≫ select (leftIncl a b) = oldInput b ≫ select (rightIncl a b)
    apply WidePullbackCone.IsLimit.hom_ext (overlapLimits old a b)
    · rw [Category.assoc, Category.assoc, widePullbackTupleFactorMap_base,
        widePullbackTupleFactorMap_base, input_base, input_base]
    · intro i
      rw [Category.assoc, Category.assoc, widePullbackTupleFactorMap_π,
        widePullbackTupleFactorMap_π, input_factor, input_factor]

private abbrev midIncl (a : Bool) (i : mid a) : old (parent a) := ⟨i.val, sub a i.property⟩
private abbrev fineIncl (a : Fin 4) (i : fine a) : mid (child a) := ⟨i.val, sub' a i.property⟩
private abbrev directIncl (a : Fin 4) (i : fine a) : old (parent (child a)) :=
  ⟨i.val, sub (child a) (sub' a i.property)⟩
private abbrev entry (a : Fin 4) : fine a := ⟨label a, rfl⟩

private abbrev intermediate := widePullbackTupleFactorFamilyRefine F 2 2 old (pieces old)
  (overlaps old) (overlapLimits old) mid parent sub (pieces mid) (overlaps mid)
  (pieceLimits mid) (overlapLimits mid) datum
private abbrev sequential := widePullbackTupleFactorFamilyRefine F 2 2 mid (pieces mid)
  (overlaps mid) (overlapLimits mid) fine child sub' (pieces fine) (overlaps fine)
  (pieceLimits fine) (overlapLimits fine) intermediate
private abbrev direct := widePullbackTupleFactorFamilyRefine F 2 2 old (pieces old)
  (overlaps old) (overlapLimits old) fine (parent ∘ child)
  (fun l ↦ (sub' l).trans (sub (child l))) (pieces fine) (overlaps fine)
  (pieceLimits fine) (overlapLimits fine) datum

-- Read the actual two native cone restrictions separately from the single restriction.
private lemma sequential_leg (a : Fin 4) (i : fine a) :
    sequential.point a ≫ (pieces fine a).π i = factorPoint false (valueLabel i.val) := by
  change ((oldInput (parent (child a)) ≫ select (midIncl (child a))) ≫ select (fineIncl a)) ≫
    (pieces fine a).π i = _
  simp only [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor (oldLabels (parent (child a))) false (midIncl (child a) (fineIncl a i))

private lemma direct_leg (a : Fin 4) (i : fine a) :
    direct.point a ≫ (pieces fine a).π i = factorPoint false (valueLabel i.val) := by
  change (oldInput (parent (child a)) ≫ select (directIncl a)) ≫ (pieces fine a).π i = _
  rw [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor (oldLabels (parent (child a))) false (directIncl a i)

example : (fun a ↦ mixed (sequential.point a ≫ (pieces fine a).π (entry a))) =
    (![256, 128, 384, 256] : Fin 4 → Factor) := by
  funext a
  rw [sequential_leg]
  simp only [mixed, point_coord]
  fin_cases a <;> decide

example : (fun a ↦ mixed (direct.point a ≫ (pieces fine a).π (entry a))) =
    (![256, 128, 384, 256] : Fin 4 → Factor) := by
  funext a
  rw [direct_leg]
  simp only [mixed, point_coord]
  fin_cases a <;> decide

example : ((sequential.point 1 ≫ (pieces fine 1).base) ≫ coord Base 2 2 0) PUnit.unit = 8 := by
  change ((((oldInput (parent (child 1)) ≫ select (midIncl (child 1))) ≫ select (fineIncl 1)) ≫
    (pieces fine 1).base) ≫ coord Base 2 2 0) PUnit.unit = _
  simp only [Category.assoc, widePullbackTupleFactorMap_base_assoc]
  rw [reassoc_of% (input_base (oldLabels (parent (child 1))) false), point_coord]
  decide

example : ((direct.point 1 ≫ (pieces fine 1).base) ≫ coord Base 2 2 0) PUnit.unit = 8 := by
  change (((oldInput (parent (child 1)) ≫ select (directIncl 1)) ≫ (pieces fine 1).base) ≫
    coord Base 2 2 0) PUnit.unit = _
  simp only [Category.assoc, widePullbackTupleFactorMap_base_assoc]
  rw [reassoc_of% (input_base (oldLabels (parent (child 1))) false), point_coord]
  decide

example : sequential = direct :=
  widePullbackTupleFactorFamilyRefine_comp F 2 2 old mid fine parent child sub sub'
    (pieces old) (overlaps old) (overlapLimits old)
    (pieces mid) (overlaps mid) (pieceLimits mid) (overlapLimits mid)
    (pieces fine) (overlaps fine) (pieceLimits fine) (overlapLimits fine) datum

end HigherTupleWidePullbackRefinementCompTests
