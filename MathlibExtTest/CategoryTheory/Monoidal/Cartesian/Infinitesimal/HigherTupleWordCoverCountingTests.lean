/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordCoverCounting
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases

/-! Three pair images form a tight cover, even with repeated local labels. -/

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

noncomputable section

namespace HigherTupleWordCoverCountingTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev T := 𝟙_ Type
private abbrev D (R : Type) [CommRing R] (n : ℕ) := higherInfinitesimalsTuple R 1 n

private def repeatFirst (j : Fin 3) : Fin 2 := if j = 1 then 1 else 0
private def pairs (i j : Fin 3) : Fin 3 := i.succAbove (repeatFirst j)

private theorem covers : CoversWords 1 pairs := by
  intro word
  obtain ⟨i, w, hw⟩ := omittedOne_coversWords (m := 2) (k := 1) (by decide) word
  refine ⟨i, fun t ↦ (w t).castSucc, fun t ↦ ?_⟩
  have h (j : Fin 2) : repeatFirst j.castSucc = j := by fin_cases j <;> rfl
  simpa only [pairs, h] using hw t

private theorem sizes (i : Fin 3) : (Finset.univ.image (pairs i)).card = 2 := by
  fin_cases i <;> decide

-- Count the ambient two-element supports and the actual supports per block independently.
example : ((Finset.univ : Finset (Fin 3)).powersetCard 2).card = 3 := by decide
example (i : Fin 3) : ((Finset.univ.image (pairs i)).powersetCard 2).card = 1 := by
  rw [Finset.card_powersetCard, sizes]
  decide

private abbrev R := ZMod 16
private def v (j : Fin 3) : R := if j = 0 then 4 else if j = 1 then 0 else 12
private def p (j : Fin 3) : T ⟶ R := ↾fun _ ↦ v j

private def point : T ⟶ D R 3 := lift R 1 3 p (by
  intro word
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_two]
  change v (word 0) * v (word 1) = 0
  have h : ∀ i j, v i * v j = 0 := by decide
  exact h _ _)

private def selectPair : T ⟶ D R 3 := point ≫ select R 1 (pairs 1)
private lemma selectPair_read (j : Fin 3) :
    (selectPair ≫ coord R 1 3 j) PUnit.unit = v (pairs 1 j) := by
  have h : selectPair ≫ coord R 1 3 j = p (pairs 1 j) := by
    unfold selectPair point
    rw [Category.assoc, select_coord, lift_coord]
  exact ConcreteCategory.congr_hom h PUnit.unit

example : (selectPair ≫ coord R 1 3 0) PUnit.unit = 4 ∧
    (selectPair ≫ coord R 1 3 1) PUnit.unit = 12 ∧
    (selectPair ≫ coord R 1 3 2) PUnit.unit = 4 :=
  ⟨selectPair_read 0, selectPair_read 1, selectPair_read 2⟩

example : (∏ t : Fin 2, selectPair ≫ coord R 1 3 t.castSucc) = 0 :=
  prod_coord R 1 3 selectPair Fin.castSucc

-- Removing the block with image `{0,1}` leaves that mixed word uncovered.
private def thin (i : Bool) (j : Fin 2) : Fin 3 :=
  if j = 0 then (if i then 1 else 0) else 2

example : ¬ CoversWords 1 thin := by
  intro cover
  obtain ⟨i, w, hw⟩ := cover (Fin.castSucc : Fin 2 → Fin 3)
  cases i
  · have h : thin false (w 1) = 1 := hw 1
    generalize hw' : w 1 = j at h
    fin_cases j <;> contradiction
  · have h : thin true (w 0) = 0 := hw 0
    generalize hw' : w 0 = j at h
    fin_cases j <;> contradiction

private abbrev E := DualNumber (DualNumber ℤ)
private def a : E := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1)
private def b : E := TrivSqZeroExt.inr 1
private def x (j : Fin 3) : E := if j = 0 then a else if j = 1 then b else 0
private def c (j : Fin 3) : T ⟶ E := ↾fun _ ↦ x j

private lemma thin_word_eq (i : Bool) (word : Fin 2 → Fin 2) :
    (∏ t, c (thin i (word t))) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_two]
  change x (thin i (word 0)) * x (thin i (word 1)) = 0
  have h (i : Bool) (j l : Fin 2) : x (thin i j) * x (thin i l) = 0 := by
    cases i <;> fin_cases j <;> fin_cases l <;> rfl
  exact h _ _ _

private def localPoint (i : Bool) : T ⟶ D E 2 :=
  lift E 1 2 (fun j ↦ c (thin i j)) (thin_word_eq i)

private lemma local_coord (i : Bool) (j : Fin 2) :
    localPoint i ≫ coord E 1 2 j = c (thin i j) := by
  unfold localPoint
  rw [lift_coord]

example : CoordinateCompatible E 1 thin localPoint := by
  intro i i' j j' h
  rw [local_coord, local_coord, h]

example : ((∏ t : Fin 2, c t.castSucc) PUnit.unit).snd.snd = 1 := by
  rw [Fin.prod_univ_two]
  change (a * b).snd.snd = 1
  rfl

example : ¬ ∃ z : T ⟶ D E 3, ∀ i, z ≫ select E 1 (thin i) = localPoint i := by
  rintro ⟨z, hz⟩
  have h (i : Bool) : z ≫ coord E 1 3 (thin i 0) = c (thin i 0) := by
    calc
      _ = (z ≫ select E 1 (thin i)) ≫ coord E 1 2 0 := by rw [Category.assoc, select_coord]
      _ = _ := by rw [hz, local_coord]
  have h₀ : z ≫ coord E 1 3 0 = c 0 := h false
  have h₁ : z ≫ coord E 1 3 1 = c 1 := h true
  have vanish := prod_coord E 1 3 z (Fin.castSucc : Fin 2 → Fin 3)
  rw [Fin.prod_univ_two] at vanish
  change (z ≫ coord E 1 3 0) * (z ≫ coord E 1 3 1) = 0 at vanish
  rw [h₀, h₁] at vanish
  have hmix := congrArg (fun y : E ↦ y.snd.snd) (ConcreteCategory.congr_hom vanish PUnit.unit)
  change (1 : ℤ) = 0 at hmix
  exact one_ne_zero hmix

-- The new bound gives the sharp inequality, separately from the native computations.
example : Nat.choose 3 2 ≤ Fintype.card (Fin 3) * Nat.choose 2 2 :=
  choose_le_card_mul_choose_of_coversWords pairs covers (fun i ↦ (sizes i).le)

end HigherTupleWordCoverCountingTest
