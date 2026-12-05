/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthReciprocalGammaBinomialTransform
import Mathlib.Tactic.NormNum

open Complex Finset MetaMathlibExt

private theorem inv_choose_two_one : (gammaBinom 2 1)⁻¹ = (1 : ℂ) / 2 := by
  have h := betaIntegral_eq_inv_gammaBinom_div 2 1 (by norm_num) (by norm_num)
  rw [betaIntegral_eval_one_right (by norm_num)] at h
  norm_num at h
  exact h.symm

private theorem inv_choose_three_one : (gammaBinom 3 1)⁻¹ = (1 : ℂ) / 3 := by
  have h := betaIntegral_eq_inv_gammaBinom_div 3 1 (by norm_num) (by norm_num)
  rw [betaIntegral_eval_one_right (by norm_num)] at h
  norm_num at h
  exact h.symm

private theorem inv_choose_three_two : (gammaBinom 3 2)⁻¹ = (1 : ℂ) / 3 := by
  have h := betaIntegral_eq_inv_gammaBinom_div 2 2 (by norm_num) (by norm_num)
  rw [betaIntegral_eq_Gamma_mul_div 2 2 (by norm_num) (by norm_num)] at h
  have h₂ : Gamma (2 : ℂ) = 1 := by norm_num [Gamma_ofNat_eq_factorial, Nat.factorial]
  have h₄ : Gamma (4 : ℂ) = 6 := by norm_num [Gamma_ofNat_eq_factorial, Nat.factorial]
  norm_num [h₂, h₄] at h
  linear_combination -2 * h

-- With 1 + t = 1 + t in the two bases and (u, v) = (1, 0), the lone left term is 1/3.
example : ∑ _ ∈ Icc (0 : ℕ) 0, (gammaBinom (1 + 1 + 0 + 1) (1 + 1))⁻¹ = (1 : ℂ) / 3 := by
  rw [show Icc (0 : ℕ) 0 = {0} by decide, sum_singleton]
  norm_num [inv_choose_three_two]

-- The two right terms contribute 2(1/2 - 1/3) = 1/3, independently of the left term.
example : (1 + 1 : ℂ) / (0 + 1) *
    ∑ k ∈ Icc (0 : ℕ) 1, (-1 : ℂ) ^ k * (gammaBinom (k + 1 + 0 + 1) (0 + 1))⁻¹ = 1 / 3 := by
  rw [show Icc (0 : ℕ) 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton]
  norm_num [inv_choose_two_one, inv_choose_three_one]

example : (gammaBinom 3 2)⁻¹ = 2 * ((gammaBinom 2 1)⁻¹ - (gammaBinom 3 1)⁻¹) := by
  have hP (t : ℂ) : ∑ _ ∈ Icc (0 : ℕ) 0, 1 * (1 + t) ^ (1 : ℕ) =
      ∑ k ∈ Icc (0 : ℕ) 1, 1 * t ^ k := by
    rw [show Icc (0 : ℕ) 0 = {0} by decide, sum_singleton,
      show Icc (0 : ℕ) 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton]
    simp
  have h := sum_inv_gammaBinom_of_binomial_poly_identity 0 0 0 1
    (fun _ => 1) (fun _ => 1) (fun _ => 1) id hP 1 0 (by norm_num) (by norm_num)
  rw [show Icc (0 : ℕ) 0 = {0} by decide, sum_singleton,
    show Icc (0 : ℕ) 1 = {0, 1} by decide, sum_insert (by decide), sum_singleton] at h
  norm_num [sub_eq_add_neg] at h ⊢
  simpa only [sub_eq_add_neg, neg_mul, neg_one_mul] using h

-- For n = 2, u = 1, v = 0, the sum is 1 - 2/3 + 1/6 and the right side is 2/4.
example :
    (∑ k ∈ range (2 + 1), (-1 : ℂ) ^ k * (Nat.choose 2 k : ℂ) *
      (gammaBinom (k + 1 + 0 + 1) (1 + 1))⁻¹) = 1 / 2 ∧
    ((1 : ℂ) + 1) / (0 + 1) * (gammaBinom (2 + 1 + 0 + 1) (0 + 1))⁻¹ = 1 / 2 := by
  have hleft (k : ℕ) : gammaBinom (k + 1 + 0 + 1) (1 + 1) = ((k + 2).choose 2 : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_zero, add_assoc, one_add_one_eq_two] using
      gammaBinom_natCast (k + 2) 2
  have hright : gammaBinom (2 + 1 + 0 + 1) (0 + 1) = 4 := by
    have h := gammaBinom_natCast 4 1
    norm_num [Nat.choose_one_right] at h ⊢
    exact h
  constructor
  · simp only [hleft]
    norm_num [sum_range_succ, Nat.choose]
  · rw [hright]
    norm_num

-- Client: use unequal parameters so the prefactor is nontrivial.
example : (∑ k ∈ range 3, (-1 : ℂ) ^ k * (Nat.choose 2 k : ℂ) *
    (gammaBinom ((k : ℂ) + 2) 2)⁻¹) = 2 * (gammaBinom 4 1)⁻¹ := by
  have h := sum_neg_one_pow_choose_inv_gammaBinom 2 1 0 (by simp) (by simp)
  norm_num [add_assoc] at h ⊢
  exact h
