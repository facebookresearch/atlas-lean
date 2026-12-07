/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleCoordinateGluing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases

/-! Two overlapping coordinate blocks can agree without satisfying the mixed equations. -/

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj DualNumber

noncomputable section

namespace HigherTupleCoordinateGluingTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] (k n : ℕ) := higherInfinitesimalsTuple A k n
private abbrev left : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
private abbrev right : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective _⟩

private lemma cover (i : Fin 3) : i ∈ Set.range left ∨ i ∈ Set.range right := by
  fin_cases i
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

private lemma last_not_left : (2 : Fin 3) ∉ Set.range left := by
  rintro ⟨i, hi⟩
  fin_cases i <;> contradiction

private abbrev read {A : Type} [CommRing A] {k n : ℕ} (z : T ⟶ D A k n) (i : Fin n) : A :=
  (z ≫ coord A k n i) PUnit.unit

private def point {A : Type} [CommRing A] (k : ℕ) {n : ℕ} (v : Fin n → A)
    (h : ∀ w : Fin (k + 1) → Fin n, ∏ i, v (w i) = 0) : T ⟶ D A k n :=
  lift A k n (fun j ↦ ↾fun _ ↦ v j) (fun w ↦ by
    apply ConcreteCategory.hom_ext
    intro t
    let g : Fin (k + 1) → (T ⟶ A) := fun i ↦ ↾fun _ ↦ v (w i)
    have he (s : Finset (Fin (k + 1))) : (∏ i ∈ s, g i) t = ∏ i ∈ s, v (w i) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.prod_empty]; rfl
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        change v (w i) * (∏ j ∈ s, g j) t = v (w i) * (∏ j ∈ s, v (w j))
        rw [ih]
    exact (he Finset.univ).trans (h w))

private lemma point_read {A : Type} [CommRing A] (k : ℕ) {n : ℕ} (v : Fin n → A)
    (h : ∀ w : Fin (k + 1) → Fin n, ∏ i, v (w i) = 0) (i : Fin n) :
    read (point k v h) i = v i := by
  have he : point k v h ≫ coord A k n i = ↾fun _ ↦ v i := by
    unfold point
    rw [lift_coord]
  exact ConcreteCategory.congr_hom he PUnit.unit

private lemma select_read {A : Type} [CommRing A] {k m n : ℕ} (z : T ⟶ D A k n)
    (e : Fin m → Fin n) (i : Fin m) : read (z ≫ select A k e) i = read z (e i) := by
  change ((z ≫ select A k e) ≫ coord A k m i) PUnit.unit = _
  rw [Category.assoc, select_coord]

private abbrev R := ZMod 8
private def vals (i : Fin 3) : R := if i = 0 then 2 else if i = 1 then 4 else 6
private lemma words (e : Fin 2 → Fin 3) (w : Fin 3 → Fin 2) : ∏ i, vals (e (w i)) = 0 := by
  rw [Fin.prod_univ_three]
  unfold vals
  split_ifs <;> decide

private abbrev a := point 2 (vals ∘ left) (words left)
private abbrev b := point 2 (vals ∘ right) (words right)

private lemma carrier_values (i : Fin 3) : gluedCoordinates R 2 left right a b i =
    ↾fun _ ↦ vals i := by
  unfold gluedCoordinates
  rcases cover i with ⟨j, rfl⟩ | h
  · rw [left.injective.extend_apply]
    apply ConcreteCategory.hom_ext
    intro t
    cases t
    exact point_read 2 (vals ∘ left) (words left) j
  · by_cases hL : i ∈ Set.range left
    · obtain ⟨j, rfl⟩ := hL
      rw [left.injective.extend_apply]
      apply ConcreteCategory.hom_ext
      intro t
      cases t
      exact point_read 2 (vals ∘ left) (words left) j
    · obtain ⟨j, rfl⟩ := h
      rw [Function.extend_apply' _ _ _ hL, right.injective.extend_apply]
      apply ConcreteCategory.hom_ext
      intro t
      cases t
      exact point_read 2 (vals ∘ right) (words right) j

private abbrev glued : T ⟶ D R 2 3 := glueTuple R 2 left right a b cover (by
  intro i j h
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  exact (point_read 2 (vals ∘ left) (words left) i).trans
    ((congrArg vals h).trans (point_read 2 (vals ∘ right) (words right) j).symm)) (by
  intro w _ _
  apply ConcreteCategory.hom_ext
  intro t
  rw [Fin.prod_univ_three, carrier_values, carrier_values, carrier_values]
  change vals (w 0) * vals (w 1) * vals (w 2) = 0
  unfold vals
  split_ifs <;> decide)

-- Compute the native lift and both selections without the image theorem.
private lemma glued_read (i : Fin 3) : read glued i = vals i := by
  have h : glued ≫ coord R 2 3 i = gluedCoordinates R 2 left right a b i := by
    unfold glued glueTuple
    rw [lift_coord]
  rw [carrier_values] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

example : read glued 0 = 2 ∧ read glued 1 = 4 ∧ read glued 2 = 6 :=
  ⟨glued_read 0, glued_read 1, glued_read 2⟩

example : read (glued ≫ select R 2 left) 0 = 2 ∧ read (glued ≫ select R 2 left) 1 = 4 ∧
    read (glued ≫ select R 2 right) 0 = 4 ∧ read (glued ≫ select R 2 right) 1 = 6 := by
  simp only [select_read, glued_read]
  exact ⟨rfl, rfl, rfl, rfl⟩

private abbrev E := DualNumber (DualNumber ℤ)
private def inner : E := TrivSqZeroExt.inl (TrivSqZeroExt.inr (1 : ℤ) : DualNumber ℤ)
private def outer : E := TrivSqZeroExt.inr 1
private lemma inner_sq : inner * inner = 0 := by
  let i : DualNumber ℤ := TrivSqZeroExt.inr 1
  calc
    inner * inner = (TrivSqZeroExt.inl (i * i) : E) := TrivSqZeroExt.inl_mul_inl _ _ _
    _ = 0 := by
      have h : i * i = 0 := TrivSqZeroExt.inr_mul_inr ℤ 1 1
      rw [h, TrivSqZeroExt.inl_zero]
private lemma outer_sq : outer * outer = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private def valL (i : Fin 2) : E := if i = 0 then inner else 0
private def valR (i : Fin 2) : E := if i = 0 then 0 else outer
private lemma wordsL (w : Fin 2 → Fin 2) : ∏ i, valL (w i) = 0 := by
  rw [Fin.prod_univ_two]
  unfold valL
  split_ifs <;> simp only [inner_sq, zero_mul, mul_zero]
private lemma wordsR (w : Fin 2 → Fin 2) : ∏ i, valR (w i) = 0 := by
  rw [Fin.prod_univ_two]
  unfold valR
  split_ifs <;> simp only [outer_sq, zero_mul, mul_zero]
private abbrev localL := point 1 valL wordsL
private abbrev localR := point 1 valR wordsR

example : read localL 1 = 0 ∧ read localR 0 = 0 :=
  ⟨point_read 1 valL wordsL 1, point_read 1 valR wordsR 0⟩

-- The glued carrier itself exhibits the mixed obstruction, even without a global point.
example :
    ((gluedCoordinates E 1 left right localL localR 0 PUnit.unit *
      gluedCoordinates E 1 left right localL localR 2 PUnit.unit).snd.snd) = 1 := by
  have h₀ : gluedCoordinates E 1 left right localL localR 0 = localL ≫ coord E 1 2 0 := by
    change gluedCoordinates E 1 left right localL localR (left 0) = _
    unfold gluedCoordinates
    rw [left.injective.extend_apply]
  have h₂ : gluedCoordinates E 1 left right localL localR 2 = localR ≫ coord E 1 2 1 := by
    unfold gluedCoordinates
    rw [Function.extend_apply' _ _ _ last_not_left]
    change Function.extend right (fun j ↦ localR ≫ coord E 1 2 j) (fun _ ↦ 0) (right 1) = _
    rw [right.injective.extend_apply]
  rw [h₀, h₂]
  change (read localL 0 * read localR 1).snd.snd = 1
  rw [point_read, point_read]
  rfl

-- Any putative native preimage has the two exclusive coordinates and hence a nonzero word.
example : ¬ ∃ z : T ⟶ D E 1 3,
    z ≫ select E 1 left = localL ∧ z ≫ select E 1 right = localR := by
  rintro ⟨z, hl, hr⟩
  have h₀ : read z 0 = inner := (select_read z left 0).symm.trans
    ((congrArg (fun w ↦ read w 0) hl).trans (point_read 1 valL wordsL 0))
  have h₂ : read z 2 = outer := (select_read z right 1).symm.trans
    ((congrArg (fun w ↦ read w 1) hr).trans (point_read 1 valR wordsR 1))
  let w : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
  have ht := prod_coord E 1 3 z w
  rw [Fin.prod_univ_two] at ht
  have h := ConcreteCategory.congr_hom ht PUnit.unit
  change read z 0 * read z 2 = 0 at h
  rw [h₀, h₂] at h
  have mixed := congrArg (fun x : E ↦ x.snd.snd) h
  change (1 : ℤ) = 0 at mixed
  exact one_ne_zero mixed

end HigherTupleCoordinateGluingTest
