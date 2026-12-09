/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomialsComplete
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Finset Topology

namespace MetaMathlibExt

-- Positive nonzero test for `tendsto_qInterpolant_div_qBracket'`:
-- With `q = 2`, `r = 2`, `k = 1`, `P(Y) = (1/7)(Y^3 - 1) - (1/3)(Y^2 - 1)` interpolates
-- `2^0 ∑_{i<N} 2^{2i} [i]_1`, and `P(2^x)/[x] → -5/21` as `x → 0` (`x ≠ 0`).
example :
    let P : Polynomial ℝ :=
      Polynomial.C (1 / 7) * (Polynomial.X ^ 3 - Polynomial.C 1) -
        Polynomial.C (1 / 3) * (Polynomial.X ^ 2 - Polynomial.C 1)
    Tendsto (fun x : ℝ => P.eval ((2 : ℝ) ^ x) / qBracket 2 x)
      (𝓝[≠] 0) (𝓝 (-5 / 21 : ℝ)) := by
  intro P
  have hP : ∀ N : ℕ, 0 < N → P.eval ((2 : ℝ) ^ N) = (2 : ℝ) ^ (1 * (1 - 1) / 2) *
      ∑ i ∈ range N, (2 : ℝ) ^ (i * 2) * ∏ j ∈ range 1, qBracket 2 ((i : ℝ) - j) := by
    intro N _
    have hsum : ∀ n : ℕ, ∑ i ∈ range n, (2 : ℝ) ^ (i * 2) * ((2 : ℝ) ^ i - 1) =
        ((2 : ℝ) ^ n) ^ 3 / 7 - 1 / 7 - (((2 : ℝ) ^ n) ^ 2 / 3 - 1 / 3) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [sum_range_succ, ih]
        have h1 : (2 : ℝ) ^ (n * 2) = ((2 : ℝ) ^ n) ^ 2 := by rw [pow_mul]
        rw [h1, pow_succ]
        ring
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, prod_range_one, Nat.cast_zero, sub_zero, qBracket, Real.rpow_natCast]
    have h2 : (2 : ℝ) - 1 = 1 := by norm_num
    simp only [h2, div_one, Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, one_mul]
    rw [hsum N]
    ring
  have hlim := tendsto_qInterpolant_div_qBracket' 2 two_pos (by norm_num) 2 1 two_pos P hP
  have hval : (-1 : ℝ) ^ 1 * (∏ j ∈ range 1, qBracket 2 ((j : ℝ) + 1)) *
      (∏ j ∈ range (2 - 1), qBracket 2 ((j : ℝ) + 1)) * (2 : ℝ) ^ (1 - ((2 : ℕ) : ℝ)) *
      ∑ i ∈ range 2, ((2 : ℝ) - 1) ^ i *
        (2 : ℝ) ^ (((i * (i + 1) / 2 : ℕ) : ℝ) - ((i * (2 - 1) : ℕ) : ℝ)) /
        ((∏ j ∈ range (2 - 1 - i), qBracket 2 ((j : ℝ) + 1)) *
          qBracket 2 ((1 + i + 1 : ℕ) : ℝ)) = (-5 / 21 : ℝ) := by
    norm_num [sum_range_succ, prod_range_succ, qBracket, Real.rpow_neg_one]
  rwa [hval] at hlim

-- Explicit `q = 2` Stirling numbers for testing `extendedCarlitzBeta_eq_sum_qStirling`.
private noncomputable def testS2 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => testS2 m k + ((2 : ℝ) ^ (k + 1) - 1) * testS2 m (k + 1)

private theorem testS2_eq_zero_of_lt {m k : ℕ} (h : m < k) : testS2 m k = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [testS2]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [testS2]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private theorem testS2_spec (m : ℕ) (x : ℝ) :
    qBracket 2 x ^ m = ∑ k ∈ range (m + 1),
      (2 : ℝ) ^ (k * (k - 1) / 2) * testS2 m k * ∏ j ∈ range k, qBracket 2 (x - j) := by
  induction m with
  | zero => simp [testS2]
  | succ m ih =>
    rw [pow_succ, ih, sum_mul]
    have hsplit : ∀ k ∈ range (m + 1),
        (2 : ℝ) ^ (k * (k - 1) / 2) * testS2 m k * (∏ j ∈ range k, qBracket 2 (x - j)) *
            qBracket 2 x =
          (2 : ℝ) ^ (k * (k - 1) / 2) * (((2 : ℝ) ^ k - 1) * testS2 m k) *
            (∏ j ∈ range k, qBracket 2 (x - j)) +
          (2 : ℝ) ^ ((k + 1) * k / 2) * testS2 m k *
            (∏ j ∈ range (k + 1), qBracket 2 (x - j)) := by
      intro k _
      have hadd : qBracket 2 x = ((2 : ℝ) ^ k - 1) + (2 : ℝ) ^ k * qBracket 2 (x - k) := by
        simp only [qBracket, Real.rpow_sub two_pos, Real.rpow_natCast]
        have h2 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h2, div_one, div_one]
        field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ t =>
          have h2 : (t + 2) * (t + 1) = (t + 1) * t + 2 * (t + 1) := by ring
          rw [Nat.add_sub_cancel, h2, Nat.add_mul_div_left _ _ two_pos]
      rw [hadd, prod_range_succ, htri, pow_add]
      ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hfirst : ∑ k ∈ range (m + 1),
        (2 : ℝ) ^ (k * (k - 1) / 2) * (((2 : ℝ) ^ k - 1) * testS2 m k) *
          (∏ j ∈ range k, qBracket 2 (x - j)) =
        ∑ k ∈ range (m + 1),
          (2 : ℝ) ^ ((k + 1) * k / 2) * (((2 : ℝ) ^ (k + 1) - 1) * testS2 m (k + 1)) *
            (∏ j ∈ range (k + 1), qBracket 2 (x - j)) := by
      rw [sum_range_succ' _ m, sum_range_succ _ m]
      simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero,
        testS2_eq_zero_of_lt (Nat.lt_succ_self m)]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel]
    rw [hfirst, ← sum_add_distrib, sum_range_succ' _ (m + 1)]
    simp only [testS2, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel]
    ring

-- Positive nonzero test for `extendedCarlitzBeta_eq_sum_qStirling`:
-- At `q = 2`, `r = 2`, `n = 2`, `β_2^{(2)} = 8/105` and both closed forms of `φ_2(2, 1)` equal
-- `-5/21`.
example : extendedCarlitzBetaPoly 2 2 2 0 = (8 / 105 : ℝ) ∧
    (-1 : ℝ) ^ 1 * (∏ j ∈ range 1, qBracket 2 ((j : ℝ) + 1)) *
      (∑ i ∈ range 2, (2 : ℝ) ^ (i * 1) *
        (∏ j ∈ range i, qBracket 2 ((2 : ℝ) - 1 - j)) /
        ∏ j ∈ range (i + 1), qBracket 2 (((1 + 2 : ℕ) : ℝ) - j)) = (-5 / 21 : ℝ) := by
  have h := extendedCarlitzBeta_eq_sum_qStirling 2 two_pos (by norm_num) 2 2 two_pos testS2
    testS2_spec
  refine ⟨?_, ?_⟩
  · rw [h.1]
    norm_num [sum_range_succ, prod_range_succ, qBracket, testS2]
  · have h2 := h.2 1
    simp only [Nat.cast_ofNat] at h2
    rw [h2]
    norm_num [sum_range_succ, prod_range_succ, qBracket, Real.rpow_neg_one]

-- Positive nonzero test for `tendsto_tsum_qBracket_bernoulli`:
-- With `r = 2` and `n = 2`, the series converges to `B_2 = 1/6`.
example : Tendsto (fun q : ℝ => ∑' k : ℕ,
    ((2 : ℝ) * q ^ (2 * k) - ((2 : ℝ) + 2) * q ^ ((2 + 1) * k)) * qBracket q k ^ (2 - 1))
    (𝓝[<] 1) (𝓝 (1 / 6 : ℝ)) := by
  have h := tendsto_tsum_qBracket_bernoulli 2 2 two_pos two_pos
  have hb : (bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_two]
    norm_num
  rwa [hb] at h

-- Positive nonzero test for `tendsto_tsum_qBracket_bernoulli` at `n = 1` (`B_1 = -1/2`).
example : Tendsto (fun q : ℝ => ∑' k : ℕ,
    ((1 : ℝ) * q ^ (1 * k) - ((1 : ℝ) + 1) * q ^ ((1 + 1) * k)) * qBracket q k ^ (1 - 1))
    (𝓝[<] 1) (𝓝 (-1 / 2 : ℝ)) := by
  have h := tendsto_tsum_qBracket_bernoulli 1 1 one_pos one_pos
  have hb : (bernoulli 1 : ℝ) = -1 / 2 := by
    rw [bernoulli_one]
    norm_num
  simpa only [hb, Nat.cast_one] using h

-- Negative boundary test for `tendsto_tsum_qBracket_bernoulli`:
-- Dropping `hr : 0 < r` (`r = 0`, while `n = 1` satisfies `0 < n`) breaks the convergence:
-- for `0 < q < 1` the series equals `-(1 - q)⁻¹`, diverging to `-∞` instead of `B_1 = -1/2`.
example : ¬ Tendsto (fun q : ℝ => ∑' k : ℕ,
    ((0 : ℝ) * q ^ (0 * k) - ((1 : ℝ) + 0) * q ^ ((0 + 1) * k)) * qBracket q k ^ (1 - 1))
    (𝓝[<] 1) (𝓝 (bernoulli 1 : ℝ)) := by
  intro hlim
  have hb : (bernoulli 1 : ℝ) = -1 / 2 := by
    rw [bernoulli_one]
    norm_num
  rw [hb] at hlim
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] 1,
      (-1 : ℝ) < ∑' k : ℕ,
        ((0 : ℝ) * q ^ (0 * k) - ((1 : ℝ) + 0) * q ^ ((0 + 1) * k)) * qBracket q k ^ (1 - 1) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨q, hqIoo, hqlt⟩ := (Filter.eventually_and.mpr ⟨hIoo, hlt⟩).exists
  have hq0 : 0 ≤ q := by linarith [hqIoo.1]
  have hq1 : q < 1 := hqIoo.2
  have hval : ∑' k : ℕ,
      ((0 : ℝ) * q ^ (0 * k) - ((1 : ℝ) + 0) * q ^ ((0 + 1) * k)) * qBracket q k ^ (1 - 1) =
      -(1 - q)⁻¹ := by
    simp only [zero_mul, zero_add, add_zero, one_mul, zero_sub, Nat.sub_self, pow_zero, mul_one,
      tsum_neg, tsum_geometric_of_lt_one hq0 hq1]
  rw [hval] at hqlt
  have hpos : 0 < 1 - q := sub_pos.mpr hq1
  have hle : 1 - q < 1 / 2 := by linarith [hqIoo.1]
  have hinv : (2 : ℝ) < (1 - q)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hpos]
    linarith
  linarith

end MetaMathlibExt
