/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectorCoequalizer
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The two selectors identify `0` with `1` and `1` with `2`, leaving labels `3` and `4`
separate. The independent inputs to expansion and descent are cubic-zero tuples over
`ZMod 27` with surviving mixed products.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSelectorCoequalizerTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev U := 𝟙_ Type
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private def left : Fin 2 → Fin 5 := ![0, 1]
private def right : Fin 2 → Fin 5 := ![1, 2]
private def classes : Fin 5 → Fin 3 := ![0, 0, 0, 1, 2]
private def representatives : Fin 3 → Fin 5 := ![0, 3, 4]

private abbrev label := Function.Coequalizer.mk left right
private theorem labels_match : classes ∘ left = classes ∘ right := by
  funext i
  fin_cases i <;> rfl

private def numbered : Function.Coequalizer left right ≃ Fin 3 where
  toFun := Function.Coequalizer.desc left right classes labels_match
  invFun i := label (representatives i)
  left_inv x := by
    refine Quot.inductionOn x fun i ↦ ?_
    have h₀ : label 0 = label 1 := Function.Coequalizer.condition left right 0
    have h₁ : label 1 = label 2 := Function.Coequalizer.condition left right 1
    fin_cases i
    · rfl
    · exact h₀
    · exact h₀.trans h₁
    · rfl
    · rfl
  right_inv i := by fin_cases i <;> rfl

private abbrev fork := selectorCoequalizerFork R 2 left right numbered
private abbrev limiting := selectorCoequalizerForkIsLimit R 2 left right numbered

private def point {n : ℕ} (a : Fin n → R) (h : ∀ i j k, a i * a j * a k = 0) : U ⟶ D n :=
  lift R 2 n (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.ext_apply (fun _ ↦ h (w 0) (w 1) (w 2)))

private theorem point_read {n : ℕ} (a : Fin n → R) (h : ∀ i j k, a i * a j * a k = 0)
    (i : Fin n) : (point a h ≫ coord R 2 n i) PUnit.unit = a i :=
  ConcreteCategory.congr_hom (lift_coord R 2 n _ _ i) PUnit.unit

private def short : Fin 3 → R := ![3, 12, 6]
private theorem short_words : ∀ i j k, short i * short j * short k = 0 := by decide
private abbrev expanded := point short short_words ≫ fork.ι

private theorem expanded_read (i : Fin 5) :
    (expanded ≫ coord R 2 5 i) PUnit.unit = short (classes i) := by
  change ((point short short_words ≫ select R 2 (fun i ↦ numbered (label i))) ≫
    coord R 2 5 i) PUnit.unit = _
  rw [Category.assoc, select_coord]
  exact point_read _ _ _

/-- The expansion repeats the chain's coordinate and keeps both other coordinates. -/
example : ∀ i : Fin 5,
    (expanded ≫ coord R 2 5 i) PUnit.unit = (![3, 3, 3, 12, 6] : Fin 5 → R) i := by
  intro i
  rw [expanded_read]
  fin_cases i <;> rfl

example : (expanded ≫ coord R 2 5 2) PUnit.unit *
    (expanded ≫ coord R 2 5 3) PUnit.unit = 9 := by
  rw [expanded_read, expanded_read]
  decide

private def long : Fin 5 → R := ![3, 3, 3, 6, 9]
private theorem long_words : ∀ i j k, long i * long j * long k = 0 := by decide
private abbrev original := point long long_words

example : (original ≫ coord R 2 5 2) PUnit.unit * (original ≫ coord R 2 5 3) PUnit.unit = 18 := by
  rw [point_read, point_read]
  decide

private theorem selection_read (a : Fin 5 → R) (ha : ∀ i j k, a i * a j * a k = 0)
    (f : Fin 2 → Fin 5) (i : Fin 2) :
    ((point a ha ≫ select R 2 f) ≫ coord R 2 2 i) PUnit.unit = a (f i) := by
  rw [Category.assoc, select_coord]
  exact point_read _ _ _

private theorem original_condition : original ≫ select R 2 left = original ≫ select R 2 right := by
  apply hom_ext R 2 2
  intro i
  apply ConcreteCategory.ext_apply
  intro x
  cases x
  rw [selection_read, selection_read]
  fin_cases i <;> rfl

private abbrev contracted : U ⟶ D 3 := Fork.IsLimit.lift limiting original original_condition

private theorem contracted_read (j : Fin 3) :
    (contracted ≫ coord R 2 3 j) PUnit.unit = long (representatives j) := by
  have h : contracted ≫ select R 2 (fun i ↦ numbered (label i)) = original :=
    Fork.IsLimit.lift_ι' limiting original original_condition
  have hc := congrArg (· ≫ coord R 2 5 (representatives j)) h
  have he : numbered (label (representatives j)) = j := numbered.apply_symm_apply j
  rw [Category.assoc, select_coord, he] at hc
  exact (ConcreteCategory.congr_hom hc PUnit.unit).trans (point_read _ _ _)

/-- The actual fork lift reads the independently supplied coordinates on the quotient. -/
example : (contracted ≫ coord R 2 3 0) PUnit.unit = 3 ∧
    (contracted ≫ coord R 2 3 1) PUnit.unit = 6 ∧
    (contracted ≫ coord R 2 3 2) PUnit.unit = 9 := by
  rw [contracted_read, contracted_read, contracted_read]
  decide

example : (contracted ≫ coord R 2 3 0) PUnit.unit *
    (contracted ≫ coord R 2 3 1) PUnit.unit = 18 := by
  rw [contracted_read, contracted_read]
  decide

private def bad : Fin 5 → R := ![3, 6, 3, 6, 9]
private theorem bad_words : ∀ i j k, bad i * bad j * bad k = 0 := by decide

/-- A legitimate cubic-zero tuple need not equalize the two restrictions. -/
example : point bad bad_words ≫ select R 2 left ≠ point bad bad_words ≫ select R 2 right := by
  intro h
  have hc := congrArg (fun z : U ⟶ D 2 ↦ (z ≫ coord R 2 2 0) PUnit.unit) h
  rw [selection_read, selection_read] at hc
  exact (by decide : (3 : R) ≠ 6) hc

end HigherTupleSelectorCoequalizerTests
