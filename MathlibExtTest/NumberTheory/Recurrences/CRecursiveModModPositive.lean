/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CRecursiveModModPositive
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum

/-! # Tests for double remainders with a positive free term -/

open MetaMathlibExt Polynomial

private theorem affine_reverse (a : ℤ) (ha : a ≠ 0) :
    (1 - C a * X).natDegree = 1 ∧ (1 - C a * X).reverse = X - C a := by
  have hd : (1 - C a * X).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp [ha]
  refine ⟨hd, ?_⟩
  rw [reverse, hd, reflect_sub, reflect_one, reflect_C_mul, reflect_one_X, pow_one, mul_one]

-- The constant sequence `1` has generating function `(1 - 2X) / ((1 - X)(1 - 2X))`.
example (c : ℕ)
    (hrep : ∀ n : ℕ, 1 ≤ n → (1 : ℤ) =
      ⌊((c : ℚ) ^ (n ^ 2) * (c : ℚ) ^ n * (((c : ℤ) ^ n - 2 : ℤ) : ℚ)) /
        ((((c : ℤ) ^ n - 1) * ((c : ℤ) ^ n - 2) : ℤ) : ℚ)⌋ % (c : ℤ) ^ n) :
    ∃ r : ℕ, ∀ n : ℕ, 1 ≤ n →
      (2 : ℤ) * (1 + 1) =
        (-((r : ℤ) ^ (n ^ 2) * (r : ℤ) ^ n * ((r : ℤ) ^ n - 2))) %
          (((r : ℤ) ^ n - 1) * ((r : ℤ) ^ n - 2)) % (r : ℤ) ^ n := by
  let A : Polynomial ℤ := 1 - C 2 * X
  let B : Polynomial ℤ := (1 - X) * A
  obtain ⟨hdA, hrA⟩ : A.natDegree = 1 ∧ A.reverse = X - C 2 := affine_reverse 2 (by decide)
  obtain ⟨hdL, hrL⟩ : (1 - X : Polynomial ℤ).natDegree = 1 ∧
      (1 - X : Polynomial ℤ).reverse = X - 1 := by
    simpa using affine_reverse 1 (by decide)
  have hA : A ≠ 0 := by
    intro h
    simp [h] at hdA
  have hL : (1 - X : Polynomial ℤ) ≠ 0 := by
    intro h
    simp [h] at hdL
  have hdB : B.natDegree = 2 := by
    dsimp only [B]
    rw [natDegree_mul hL hA, hdL, hdA]
  have hrB : B.reverse = (X - 1) * (X - C 2) := by
    rw [show B = (1 - X) * A from rfl, reverse_mul_of_domain, hrL, hrA]
  have hgf : PowerSeries.mk (fun _ : ℕ => (1 : ℤ)) * (B : PowerSeries ℤ) = (A : PowerSeries ℤ) := by
    have hgeom : PowerSeries.mk (fun _ : ℕ => (1 : ℤ)) * (1 - PowerSeries.X) = 1 :=
      PowerSeries.mk_one_mul_one_sub_eq_one ℤ
    rw [show B = (1 - X) * A from rfl, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, ← mul_assoc, hgeom, one_mul]
  have hα : B.reverse.coeff 0 = 2 := by norm_num [hrB]
  have hpos : 0 < B.reverse.coeff 0 := by norm_num [hα]
  simpa [hdA, hdB, hrA, hrB, hα] using
    (exists_mod_mod_representation_of_pos_free_term (fun _ => 1) A B c
      (by simp [B, A]) (by simp [hdA, hdB]) hA hgf
      (by simpa [hdA, hdB, hrA, hrB] using hrep) hpos)

-- At base 8 and index 1, the two remainders of the negated numerator are 36 and 4.
-- Without the negation they are 6 and 6, so this checks the positive-term branch.
example : (-((8 : ℤ) ^ (1 ^ 2) * 8 ^ 1 * (8 ^ 1 - 2))) %
    ((8 ^ 1 - 1) * (8 ^ 1 - 2)) % 8 ^ 1 = 2 * (1 + 1) := by decide

example : (-((8 : ℤ) ^ (2 ^ 2) * 8 ^ 2 * (8 ^ 2 - 2))) %
    ((8 ^ 2 - 1) * (8 ^ 2 - 2)) % 8 ^ 2 = 2 * (1 + 1) := by decide

private theorem reverse_one_add_X_coeff_zero : (1 + X : Polynomial ℤ).reverse.coeff 0 = 1 := by
  have hd : (1 + X : Polynomial ℤ).natDegree = 1 := by
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp
  rw [coeff_zero_reverse, leadingCoeff, hd, coeff_add, coeff_one, coeff_X_one]
  simp

-- The zero sequence satisfies the other hypotheses, in any div-mod base `c`.
example (c : ℕ) :
    let A : Polynomial ℤ := 0
    let B : Polynomial ℤ := 1 + X
    B.coeff 0 = 1 ∧ A.natDegree < B.natDegree ∧
      PowerSeries.mk (fun _ => (0 : ℤ)) * (B : PowerSeries ℤ) = (A : PowerSeries ℤ) ∧
      (∀ n : ℕ, 1 ≤ n → (0 : ℤ) =
        ⌊((c : ℚ) ^ (n ^ 2) * (c : ℚ) ^ (n * (B.natDegree - A.natDegree)) *
            A.reverse.eval ((c : ℤ) ^ n)) / B.reverse.eval ((c : ℤ) ^ n)⌋ % (c : ℤ) ^ n) ∧
      0 < B.reverse.coeff 0 := by
  have hzero : PowerSeries.mk (fun _ => (0 : ℤ)) = 0 := by
    ext n
    simp
  dsimp only
  rw [reverse_one_add_X_coeff_zero]
  simp [hzero]

-- Compute both sides independently at base zero, then exercise the public counterexample.
example :
    let A : Polynomial ℤ := 0
    let B : Polynomial ℤ := 1 + X
    let n : ℕ := 1
    let lhs := B.reverse.coeff 0 * ((0 : ℤ) + 1)
    let rhs := (-((0 : ℤ) ^ (n ^ 2) * (0 : ℤ) ^ (n * (B.natDegree - A.natDegree)) *
      A.reverse.eval ((0 : ℤ) ^ n))) % B.reverse.eval ((0 : ℤ) ^ n) % (0 : ℤ) ^ n
    lhs = 1 ∧ rhs = 0 ∧ lhs ≠ rhs := by
  dsimp only
  exact ⟨by rw [reverse_one_add_X_coeff_zero]; simp, by simp,
    mod_mod_of_pos_free_term_zero_numerator_counterexample 0⟩
