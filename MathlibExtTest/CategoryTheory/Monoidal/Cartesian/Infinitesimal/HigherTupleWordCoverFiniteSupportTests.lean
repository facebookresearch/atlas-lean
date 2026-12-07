/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordCoverFiniteSupport
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases

/-! The pair facets detect repeated cubic words, but not the cube with three distinct labels. -/

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

noncomputable section

namespace HigherTupleWordCoverFiniteSupportTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := DualNumber (DualNumber (DualNumber ℤ))
private abbrev T := 𝟙_ Type
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private def a : R := TrivSqZeroExt.inl (TrivSqZeroExt.inl (TrivSqZeroExt.inr 1))
private def b : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)
private def c : R := TrivSqZeroExt.inr 1
private def axis (i : Fin 3) : R := if i = 0 then a else if i = 1 then b else c
private def p (i : Fin 3) : T ⟶ R := ↾fun _ ↦ axis i
private abbrev pairs (i : Fin 3) : Fin 2 → Fin 3 := i.succAbove

private lemma axis_sq (i : Fin 3) : axis i * axis i = 0 := by
  fin_cases i <;> rfl

private lemma localEquations (i : Fin 3) (w : Fin 3 → Fin 2) :
    (∏ t, p (pairs i (w t))) = 0 := by
  apply ConcreteCategory.hom_ext
  intro u
  rw [Fin.prod_univ_three]
  change axis (pairs i (w 0)) * axis (pairs i (w 1)) * axis (pairs i (w 2)) = 0
  have cases₂ (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have sandwich (j l : Fin 2) : axis (pairs i j) * axis (pairs i l) * axis (pairs i j) = 0 := by
    rw [_root_.mul_comm (axis (pairs i j)) (axis (pairs i l)), mul_assoc, axis_sq, mul_zero]
  rcases cases₂ (w 0) with h₀ | h₀ <;> rcases cases₂ (w 1) with h₁ | h₁ <;>
    rcases cases₂ (w 2) with h₂ | h₂ <;> rw [h₀, h₁, h₂]
  all_goals
    first
    | rw [axis_sq, zero_mul]
    | rw [mul_assoc, axis_sq, mul_zero]
    | exact sandwich _ _

private def localPoint (i : Fin 3) : T ⟶ D 2 :=
  lift R 2 2 (fun j ↦ p (pairs i j)) (localEquations i)

private lemma local_coord (i : Fin 3) (j : Fin 2) :
    localPoint i ≫ coord R 2 2 j = p (pairs i j) := by
  unfold localPoint
  rw [lift_coord]

example : CoordinateCompatible R 2 pairs localPoint := by
  intro i i' j j' h
  rw [local_coord, local_coord, h]

-- In the facet omitting label two, the local word (0,0,1) reads the repeated mixed word.
private def repeated (t : Fin 3) : Fin 2 := if t = 2 then 1 else 0

example : ∃ i, ∃ w : Fin 3 → Fin 2, ∀ t, pairs i (w t) = if t = 2 then 1 else 0 := by
  refine ⟨2, repeated, ?_⟩
  intro t
  fin_cases t <;> rfl

private def singletonRead (j : Fin 2) : R :=
  (localPoint 2 ≫ select R 2 (fun _ : Fin 1 ↦ j) ≫ coord R 2 1 0) PUnit.unit

example : (singletonRead 0).fst.fst.snd = 1 ∧ (singletonRead 1).fst.snd.fst = 1 := by
  unfold singletonRead
  rw [select_coord, select_coord, local_coord, local_coord]
  exact ⟨rfl, rfl⟩

example : (∏ t, localPoint 2 ≫ coord R 2 2 (repeated t)) = 0 :=
  prod_coord R 2 2 (localPoint 2) repeated

example : ¬ ∃ i, ∃ w : Fin 3 → Fin 2, ∀ t, pairs i (w t) = t := by
  rintro ⟨i, w, hw⟩
  exact Fin.succAbove_ne i (w i) (hw i)

private lemma mixed_read : ((∏ t, p t) PUnit.unit).snd.snd.snd = 1 := by
  rw [Fin.prod_univ_three]
  change (a * b * c).snd.snd.snd = 1
  rfl

-- A tuple restricting to the three actual facets would kill the distinct-label word.
example : ¬ ∃ z : T ⟶ D 3, ∀ i, z ≫ select R 2 (pairs i) = localPoint i := by
  rintro ⟨z, hz⟩
  have hcoord (j : Fin 3) : z ≫ coord R 2 3 j = p j := by
    have hit : ∃ i : Fin 3, ∃ t : Fin 2, pairs i t = j := by
      fin_cases j
      · exact ⟨2, 0, rfl⟩
      · exact ⟨2, 1, rfl⟩
      · exact ⟨0, 1, rfl⟩
    obtain ⟨i, t, rfl⟩ := hit
    calc
      z ≫ coord R 2 3 (pairs i t) = (z ≫ select R 2 (pairs i)) ≫ coord R 2 2 t := by
        rw [Category.assoc, select_coord]
      _ = p (pairs i t) := by rw [hz, local_coord]
  have h := prod_coord R 2 3 z id
  simp only [id_eq, hcoord] at h
  have hs := congrArg (fun x : R ↦ x.snd.snd.snd)
    (ConcreteCategory.congr_hom h PUnit.unit)
  change ((∏ t, p t) PUnit.unit).snd.snd.snd = 0 at hs
  rw [mixed_read] at hs
  exact one_ne_zero hs

-- In this test the maximal support is the full set; no pair contains it.
example : ¬ CoversWords 2 pairs := by
  intro h
  obtain ⟨i, hi⟩ := (coversWords_iff_maximal_support pairs).mp h Finset.univ
    ⟨0, Finset.mem_univ _⟩ (by simp)
  obtain ⟨t, ht⟩ := hi (show i ∈ (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) by simp)
  exact Fin.succAbove_ne i t ht

-- With only two labels and large order, the two-label support still has to be tested.
example : CoversWords 5 (fun _ : Unit ↦ (id : Fin 2 → Fin 2)) := by
  apply (coversWords_iff_maximal_support _).mpr
  exact fun s _ _ ↦ ⟨(), fun j _ ↦ ⟨j, rfl⟩⟩

example : CoversWords 2 (fun i : PEmpty.{1} ↦ (PEmpty.elim i : Fin 0 → Fin 0)) := by
  apply (coversWords_iff_maximal_support _).mpr
  rintro s ⟨j, _⟩
  exact Fin.elim0 j

end HigherTupleWordCoverFiniteSupportTest
