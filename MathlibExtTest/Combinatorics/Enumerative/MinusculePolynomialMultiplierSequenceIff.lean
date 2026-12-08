/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialMultiplierSequenceIff

/-!
# Tests of the multiplier sequence characterization

Positive geometric weights exercise preservation and the binomial criterion at degree three.
The converse is applied to a quadratic with roots on both sides of the origin. A sequence
supported at index two uses the forward direction to obtain splitting of `C 6 * X ^ 2`;
its roots, all zero, are computed directly.

Source: Ming-Jian Ding and Jiang Zeng, *Some New Results on the Minuscule Polynomials of Type A*,
Journal of Integer Sequences 28 (2025), Article 25.1.2, Lemma 18 (Pólya and Schur).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.MinusculePolynomialMultiplierSequenceIff

open MetaMathlibExt Polynomial

private theorem geometric_transform (a : ℝ) (p : ℝ[X]) :
    (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * a ^ k) * X ^ k) =
      p.comp (C a * X) := by
  classical
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← C_mul]

private theorem geometric_preserves (a : ℝ) :
    ∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k * a ^ k) * X ^ k).Splits := by
  intro p hp
  rw [geometric_transform]
  exact hp.comp_of_natDegree_le_one ((natDegree_C_mul_le _ _).trans natDegree_X_le)

private theorem geometric_criterion (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * (2 : ℝ) ^ k) * X ^ k).Splits ∧
      ((∀ x ∈ (∑ k ∈ Finset.range (n + 1),
          C ((n.choose k : ℝ) * (2 : ℝ) ^ k) * X ^ k).roots, 0 ≤ x) ∨
        ∀ x ∈ (∑ k ∈ Finset.range (n + 1),
          C ((n.choose k : ℝ) * (2 : ℝ) ^ k) * X ^ k).roots, x ≤ 0) := by
  have heq : (∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℝ) * (2 : ℝ) ^ k) * X ^ k) = (C 2 * X + 1 : ℝ[X]) ^ n := by
    have h := geometric_transform 2 ((X + 1) ^ n)
    have hd : ((X + 1 : ℝ[X]) ^ n).natDegree = n := by
      simpa only [C_1] using (natDegree_pow_X_add_C n (1 : ℝ))
    rw [hd] at h
    simpa only [coeff_X_add_one_pow, pow_comp, add_comp, X_comp, one_comp] using h
  rw [heq]
  constructor
  · have hlin : (C 2 * X + 1 : ℝ[X]).Splits := Splits.of_natDegree_le_one (by
      exact (natDegree_add_le _ _).trans (by norm_num [natDegree_C_mul_le]))
    exact hlin.pow n
  · right
    intro x hx
    have hroot := (mem_roots (ne_zero_of_mem_roots hx)).mp hx
    simp only [IsRoot.def, eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_one] at hroot
    have hbase : (2 : ℝ) * x + 1 = 0 := by
      by_contra hb
      exact pow_ne_zero n hb hroot
    linarith

example :
    (∑ k ∈ Finset.range 4, C (((3 : ℕ).choose k : ℝ) * (2 : ℝ) ^ k) * X ^ k).Splits ∧
      ((∀ x ∈ (∑ k ∈ Finset.range 4,
          C (((3 : ℕ).choose k : ℝ) * (2 : ℝ) ^ k) * X ^ k).roots, 0 ≤ x) ∨
        ∀ x ∈ (∑ k ∈ Finset.range 4,
          C (((3 : ℕ).choose k : ℝ) * (2 : ℝ) ^ k) * X ^ k).roots, x ≤ 0) := by
  exact (multiplier_sequence_iff (fun k => (2 : ℝ) ^ k)
    (fun k => pow_nonneg (by norm_num) k)).mp (geometric_preserves 2) 3 (by omega)

example :
    (∑ k ∈ Finset.range (((X - C 1) * (X + C 3) : ℝ[X]).natDegree + 1),
      C (((X - C 1) * (X + C 3) : ℝ[X]).coeff k * (2 : ℝ) ^ k) * X ^ k).Splits := by
  exact (multiplier_sequence_iff (fun k => (2 : ℝ) ^ k)
    (fun k => pow_nonneg (by norm_num) k)).mpr (fun n _ => geometric_criterion n) _
      ((Splits.X_sub_C 1).mul (Splits.X_add_C 3))

private theorem supported_square_preserves :
    ∀ p : ℝ[X], p.Splits →
      (∑ k ∈ Finset.range (p.natDegree + 1),
        C (p.coeff k * (if k = 2 then (1 : ℝ) else 0)) * X ^ k).Splits := by
  classical
  intro p _
  have heq : (∑ k ∈ Finset.range (p.natDegree + 1),
      C (p.coeff k * (if k = 2 then (1 : ℝ) else 0)) * X ^ k) = C (p.coeff 2) * X ^ 2 := by
    rw [Finset.sum_eq_single 2]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h2
      have hk : p.natDegree < 2 := by
        simp only [Finset.mem_range] at h2
        omega
      simp [coeff_eq_zero_of_natDegree_lt hk]
  rw [heq]
  exact (Splits.X.pow 2).C_mul _

example :
    (∑ k ∈ Finset.range 5,
      C (((4 : ℕ).choose k : ℝ) * (if k = 2 then (1 : ℝ) else 0)) * X ^ k).Splits ∧
      (∀ x ∈ (∑ k ∈ Finset.range 5,
        C (((4 : ℕ).choose k : ℝ) * (if k = 2 then (1 : ℝ) else 0)) * X ^ k).roots, 0 ≤ x) ∧
      (0 : ℝ) ∈ (∑ k ∈ Finset.range 5,
        C (((4 : ℕ).choose k : ℝ) * (if k = 2 then (1 : ℝ) else 0)) * X ^ k).roots := by
  have h := (multiplier_sequence_iff (fun k => if k = 2 then (1 : ℝ) else 0)
    (fun k => by split_ifs <;> norm_num)).mp supported_square_preserves 4 (by omega)
  have heq : (∑ k ∈ Finset.range 5,
      C (((4 : ℕ).choose k : ℝ) * (if k = 2 then (1 : ℝ) else 0)) * X ^ k) = C 6 * X ^ 2 := by
    norm_num [Finset.sum_range_succ, Nat.choose]
  refine ⟨h.1, ?_, ?_⟩
  · rw [heq, roots_C_mul_X_pow (by norm_num : (6 : ℝ) ≠ 0)]
    simp
  · rw [heq, roots_C_mul_X_pow (by norm_num : (6 : ℝ) ≠ 0)]
    simp

end MathlibExtTest.Combinatorics.Enumerative.MinusculePolynomialMultiplierSequenceIff
