/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CarlitzBetaClosedForms

namespace MetaMathlibExt

open Finset

private lemma qBracket_at_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (j : ℕ) :
    qBracket q (j : ℝ) = (q ^ j - 1) / (q - 1) := by
  simpa only [sub_zero, Real.rpow_zero, one_mul, Real.rpow_natCast]
    using qBracket_sub hq0 hq1 (j : ℝ) 0

private lemma qBracket_two_two : qBracket 2 2 = 3 := by
  have h := qBracket_at_nat (q := 2) (by norm_num) (by norm_num) 2
  norm_num at h
  exact h

private lemma qBracket_two_three : qBracket 2 3 = 7 := by
  have h := qBracket_at_nat (q := 2) (by norm_num) (by norm_num) 3
  norm_num at h
  exact h

-- Order zero uses the exceptional coefficient at k = 0, including when q is below one.
example (x : ℝ) : extendedCarlitzBetaPoly (1 / 2) 0 0 x = 1 := by
  simpa using (extendedCarlitzBetaPoly_closed_forms (1 / 2) (by norm_num) (by norm_num) 0).1 0 x

-- The degree-one binomial expansion at order zero reduces to the bracket at every real argument.
example (x : ℝ) : extendedCarlitzBetaPoly 2 0 1 x = qBracket 2 x := by
  have hq : (2 : ℝ) ≠ 1 := by norm_num
  have h := (extendedCarlitzBetaPoly_closed_forms 2 (by norm_num) hq 0).2.1 1 x
  simpa [sum_range_succ, extendedCarlitzBetaPoly_zero, carlitzEtaPoly_zero,
    carlitzEtaPoly_one_zero hq] using h

-- At positive order the recurrence determines the value at its first applicable degree.
example : extendedCarlitzBetaPoly 2 1 2 0 = 2 / 21 := by
  have h := extendedCarlitzBetaPoly_closed_forms 2 (by norm_num) (by norm_num) 1
  have h0 := h.1 0 0
  have h1 := h.1 1 0
  have h2 := h.2.2 2 (by decide)
  norm_num [sum_range_succ, qBracket_one (show (2 : ℝ) ≠ 1 by norm_num), qBracket_two_two] at h0 h1
  norm_num [sum_range_succ] at h2
  linarith

-- Degrees zero and one of the corollary, computed without the Stirling expansion theorem.
-- The rows are (1) and (0,1), so the expected right sides are 1/[2] and -1/[3].
example :
    carlitzBetaPoly 2 0 0 + 2 * carlitzBetaPoly 2 1 0 = 1 / qBracket 2 2 ∧
    carlitzBetaPoly 2 1 0 + 2 * carlitzBetaPoly 2 2 0 = -1 / qBracket 2 3 := by
  have hq : (2 : ℝ) ≠ 1 := by norm_num
  have h := (extendedCarlitzBetaPoly_closed_forms 2 (by norm_num) hq 1).1
  have h1 := h 1 0
  have h2 := h 2 0
  norm_num [sum_range_succ, extendedCarlitzBetaPoly_one (by norm_num) hq,
    qBracket_one hq, qBracket_two_two, qBracket_two_three] at h1 h2
  rw [carlitzBetaPoly_zero hq, h1, h2, qBracket_two_two, qBracket_two_three]
  norm_num

example :
    carlitzBetaPoly (1 / 2) 0 0 + (1 / 2) * carlitzBetaPoly (1 / 2) 1 0 = 2 / 3 ∧
    carlitzBetaPoly (1 / 2) 1 0 + (1 / 2) * carlitzBetaPoly (1 / 2) 2 0 = -4 / 7 := by
  have hq₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hq₁ : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have b2 := qBracket_at_nat hq₀ hq₁ 2
  have b3 := qBracket_at_nat hq₀ hq₁ 3
  norm_num at b2 b3
  have h := (extendedCarlitzBetaPoly_closed_forms (1 / 2) hq₀ hq₁ 1).1
  have h1 := h 1 0
  have h2 := h 2 0
  norm_num [sum_range_succ, extendedCarlitzBetaPoly_one hq₀ hq₁,
    qBracket_one hq₁, b2, b3] at h1 h2
  rw [carlitzBetaPoly_zero hq₁, h1, h2]
  norm_num

-- Client: the full expansion hypothesis forces the degree-one row to be (0,1).
example (S : ℕ → ℕ → ℝ)
    (hS : ∀ (m : ℕ) (x : ℝ), qBracket 2 x ^ m = ∑ k ∈ range (m + 1),
      (2 : ℝ) ^ (k * (k - 1) / 2) * S m k * ∏ j ∈ range k, qBracket 2 (x - j)) :
    carlitzBetaPoly 2 1 0 + 2 * carlitzBetaPoly 2 2 0 = -1 / 7 := by
  have hq : (2 : ℝ) ≠ 1 := by norm_num
  have hz := hS 1 0
  have ho := hS 1 1
  norm_num [sum_range_succ, prod_range_succ, qBracket_zero, qBracket_one hq] at hz ho
  have h10 : S 1 0 = 0 := hz.symm
  have h11 : S 1 1 = 1 := by linarith only [ho, h10]
  simpa [sum_range_succ, prod_range_succ, h10, h11, qBracket_one hq, qBracket_two_three,
    show (1 : ℝ) + 2 = 3 by norm_num]
    using carlitzBeta_add_mul_succ_eq_sum_qStirling 2 (by norm_num) hq 1 S hS

-- Degree two is the first row with a nontrivial normalization. Its kernel values are
-- -1/[3] and [2]/[4]; the ordinary Bernoulli values independently give 2/35.
example : carlitzBetaPoly 2 2 0 + 2 * carlitzBetaPoly 2 3 0 = 2 / 35 := by
  have hq : (2 : ℝ) ≠ 1 := by norm_num
  have hb4 := qBracket_at_nat (q := 2) (by norm_num) hq 4
  norm_num at hb4
  have h := (extendedCarlitzBetaPoly_closed_forms 2 (by norm_num) hq 1).1
  have h2 := h 2 0
  have h3 := h 3 0
  norm_num [sum_range_succ, extendedCarlitzBetaPoly_one (by norm_num) hq,
    qBracket_one hq, qBracket_two_two, qBracket_two_three, hb4] at h2 h3
  rw [h2, h3]
  norm_num

-- Client: evaluation at x = 0, 1, 2 forces the normalized row (0, 1, 1).
example (S : ℕ → ℕ → ℝ)
    (hS : ∀ (m : ℕ) (x : ℝ), qBracket 2 x ^ m = ∑ k ∈ range (m + 1),
      (2 : ℝ) ^ (k * (k - 1) / 2) * S m k * ∏ j ∈ range k, qBracket 2 (x - j)) :
    carlitzBetaPoly 2 2 0 + 2 * carlitzBetaPoly 2 3 0 = 2 / 35 := by
  have hq : (2 : ℝ) ≠ 1 := by norm_num
  have hz := hS 2 0
  have ho := hS 2 1
  have ht := hS 2 2
  norm_num [sum_range_succ, prod_range_succ, qBracket_zero, qBracket_one hq,
    qBracket_two_two] at hz ho ht
  have h20 : S 2 0 = 0 := by linarith only [hz]
  have h21 : S 2 1 = 1 := by linarith only [ho, h20]
  have h22 : S 2 2 = 1 := by linarith only [ht, h20, h21]
  have hb4 := qBracket_at_nat (q := 2) (by norm_num) hq 4
  norm_num at hb4
  have h := carlitzBeta_add_mul_succ_eq_sum_qStirling 2 (by norm_num) hq 2 S hS
  norm_num [sum_range_succ, prod_range_succ, h20, h21, h22, qBracket_one hq,
    qBracket_two_two, qBracket_two_three, hb4] at h ⊢
  exact h

end MetaMathlibExt
