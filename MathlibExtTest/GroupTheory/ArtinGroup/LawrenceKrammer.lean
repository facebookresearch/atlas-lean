/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ArtinGroup.LawrenceKrammer.Faithfulness
import Mathlib.Tactic.NormNum

/-! # Tests for the Lawrence–Krammer representation -/

open CoxeterMatrix CoxeterMatrix.ArtinGroup

noncomputable section

private theorem half_real_pos : (0 : ℝ) < 1 / 2 := by norm_num
private theorem half_real_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

example (g : (CoxeterMatrix.A (0 - 1)).ArtinGroup) : g = 1 := by
  apply lawrenceKrammerMatrix_injective 0 (1 / 2) half_real_pos half_real_lt_one
  apply Units.ext
  apply Matrix.ext
  intro i _
  exact Fin.elim0 i.1.1

example (g : (CoxeterMatrix.A (1 - 1)).ArtinGroup) : g = 1 := by
  apply lawrenceKrammerMatrix_injective 1 (1 / 2) half_real_pos half_real_lt_one
  apply Units.ext
  apply Matrix.ext
  intro i _
  have := i.property
  omega

private def pair01 : LawrenceKrammerIndex 2 := ⟨(0, 1), by decide⟩

example (q : ℝ) (hq : q ≠ 0) :
    (lawrenceKrammerRep 2 q hq (ArtinGroup.of (CoxeterMatrix.A 1) 0)).val
        (Pi.basisFun (LaurentPolynomial ℝ) _ pair01) pair01 =
      LaurentPolynomial.T 1 * LaurentPolynomial.C q ^ 2 := by
  rw [lawrenceKrammerRep_of_basis]
  simp [pair01, lawrenceKrammerColumn, lawrenceKrammerVector]

example (q : ℝ) (hq : q ≠ 0) :
    (lawrenceKrammerMatrix 2 q hq (ArtinGroup.of (CoxeterMatrix.A 1) 0)).val pair01 pair01 =
      RatFunc.X * RatFunc.C q ^ 2 := by
  rw [lawrenceKrammerMatrix_of_apply]
  simp [pair01, lawrenceKrammerColumn, lawrenceKrammerVector]

private def a : LawrenceKrammerIndex 3 := ⟨(0, 1), by decide⟩
private def b : LawrenceKrammerIndex 3 := ⟨(0, 2), by decide⟩
private def c : LawrenceKrammerIndex 3 := ⟨(1, 2), by decide⟩

private theorem pair_cases (i : LawrenceKrammerIndex 3) : i = a ∨ i = b ∨ i = c := by
  revert i
  decide

example (q : ℝ) (hq : q ≠ 0) (i j : LawrenceKrammerIndex 3) :
    (lawrenceKrammerMatrix 3 q hq (ArtinGroup.of (CoxeterMatrix.A 2) 0)).val i j =
      if i = a ∧ j = a then RatFunc.X * RatFunc.C q ^ 2
      else if i = a ∧ j = b then RatFunc.X * RatFunc.C q * (RatFunc.C q - 1)
      else if i = c ∧ j = b then RatFunc.C q
      else if i = b ∧ j = c then 1
      else if i = c ∧ j = c then 1 - RatFunc.C q else 0 := by
  rw [lawrenceKrammerMatrix_of_apply]
  rcases pair_cases i with rfl | rfl | rfl <;> rcases pair_cases j with rfl | rfl | rfl <;>
    simp [a, b, c, lawrenceKrammerColumn, lawrenceKrammerVector, smul_eq_mul]

example (q : ℝ) (hq : q ≠ 0) (i j : LawrenceKrammerIndex 3) :
    (lawrenceKrammerMatrix 3 q hq (ArtinGroup.of (CoxeterMatrix.A 2) 1)).val i j =
      if i = a ∧ j = a then 1 - RatFunc.C q
      else if i = b ∧ j = a then RatFunc.C q
      else if i = a ∧ j = b then 1
      else if i = c ∧ j = b then RatFunc.X * RatFunc.C q ^ 2 * (RatFunc.C q - 1)
      else if i = c ∧ j = c then RatFunc.X * RatFunc.C q ^ 2 else 0 := by
  rw [lawrenceKrammerMatrix_of_apply]
  rcases pair_cases i with rfl | rfl | rfl <;> rcases pair_cases j with rfl | rfl | rfl <;>
    simp [a, b, c, lawrenceKrammerColumn, lawrenceKrammerVector, smul_eq_mul]

private def pair03 : LawrenceKrammerIndex 4 := ⟨(0, 3), by decide⟩
private def pair12 : LawrenceKrammerIndex 4 := ⟨(1, 2), by decide⟩
private def pair23 : LawrenceKrammerIndex 4 := ⟨(2, 3), by decide⟩

-- The first strand count at which the crossing and unaffected columns can occur.
example (q : ℝ) (hq : q ≠ 0) :
    (lawrenceKrammerMatrix 4 q hq (ArtinGroup.of (CoxeterMatrix.A 3) 1)).val pair12 pair03 =
      RatFunc.X * RatFunc.C q * (RatFunc.C q - 1) ^ 2 := by
  rw [lawrenceKrammerMatrix_of_apply]
  simp [pair03, pair12, lawrenceKrammerColumn, lawrenceKrammerVector, smul_eq_mul]

example (q : ℝ) (hq : q ≠ 0) :
    (lawrenceKrammerMatrix 4 q hq (ArtinGroup.of (CoxeterMatrix.A 3) 0)).val pair23 pair23 = 1 := by
  rw [lawrenceKrammerMatrix_of_apply]
  simp [pair23, lawrenceKrammerColumn, lawrenceKrammerVector]

example :
    Function.Injective (lawrenceKrammerRep 3 (1 / 2) (ne_of_gt half_real_pos)) :=
  lawrenceKrammerRep_injective 3 (1 / 2) half_real_pos half_real_lt_one

example :
    ∃ f : (CoxeterMatrix.A 2).ArtinGroup →* Matrix.GeneralLinearGroup (Fin 3) (RatFunc ℝ),
      Function.Injective f :=
  braidGroup_isLinear 3

example : Fintype.card (LawrenceKrammerIndex 3) = 3 := by
  simpa using card_lawrenceKrammerIndex 3

example : ¬ ∃ q : ℝ, q = 0 ∧ 0 < q ∧ q < 1 := by rintro ⟨_, rfl, h, _⟩; exact (lt_irrefl 0) h

example : ¬ ∃ q : ℝ, q = 1 ∧ 0 < q ∧ q < 1 := by rintro ⟨_, rfl, _, h⟩; exact (lt_irrefl 1) h
