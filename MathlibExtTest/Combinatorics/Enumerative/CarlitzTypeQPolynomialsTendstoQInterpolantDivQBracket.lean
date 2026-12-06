/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomialsTendstoQInterpolantDivQBracket

namespace MathlibExtTest.Combinatorics.Enumerative.CarlitzTypeQPolynomialsTendstoQInterpolantDivQBracket

open Filter Finset MetaMathlibExt Topology

/-- For `q = 2`, `r = 2` and `k = 1` the interpolant is `(X - 1)(X - 2)(X/7 + 2/21)`. -/
private noncomputable def testP : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) *
    (Polynomial.C (1/7 : ℝ) * Polynomial.X + Polynomial.C (2/21 : ℝ))

private theorem testP_eval_eq (N : ℕ) :
    testP.eval ((2 : ℝ) ^ N) = ∑ i ∈ range N, (2 : ℝ) ^ (i * 2) * (2 ^ i - 1) := by
  induction N with
  | zero =>
    simp only [pow_zero, sum_range_zero, testP, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add]
    norm_num
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have h2n : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
    have hsq : (2 : ℝ) ^ (n * 2) = ((2 : ℝ) ^ n) ^ 2 := pow_mul 2 n 2
    rw [h2n, hsq]
    simp only [testP, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_add]
    ring

private theorem testP_hP : ∀ N : ℕ, 0 < N → testP.eval ((2 : ℝ) ^ N)
    = (2 : ℝ) ^ (1 * (1 - 1) / 2) *
      ∑ i ∈ range N, (2 : ℝ) ^ (i * 2) *
        ∏ j ∈ range 1, qBracket 2 ((i : ℝ) - j) := by
  intro N _
  have hRHS : (2 : ℝ) ^ (1 * (1 - 1) / 2) *
      ∑ i ∈ range N, (2 : ℝ) ^ (i * 2) * ∏ j ∈ range 1, qBracket 2 ((i : ℝ) - j) =
      ∑ i ∈ range N, (2 : ℝ) ^ (i * 2) * (2 ^ i - 1) := by
    have hexp : 1 * (1 - 1) / 2 = 0 := by norm_num
    rw [hexp, pow_zero, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Finset.prod_range_one]
    have hcast : ((i : ℝ) - ((0 : ℕ) : ℝ)) = (i : ℝ) := by simp
    rw [hcast, qBracket, Real.rpow_natCast]
    norm_num
  rw [testP_eval_eq, ← hRHS]

-- The interpolant above satisfies the hypotheses with `q = 2`, `r = 2` and `k = 1`.
example := tendsto_qInterpolant_div_qBracket (2 : ℝ) two_pos (by norm_num) 2 1 two_pos
  testP testP_hP

-- For this instance the closed form is `-1 * [1] * (1/[3] + 2[1]/([3][2])) = -5/21`.
example : Tendsto (fun x : ℝ => testP.eval ((2 : ℝ) ^ x) / qBracket 2 x) (𝓝[≠] 0)
    (𝓝 (-5/21 : ℝ)) := by
  have h := tendsto_qInterpolant_div_qBracket (2 : ℝ) two_pos (by norm_num) 2 1 two_pos
    testP testP_hP
  convert h using 2
  have hb1 : qBracket (2 : ℝ) 1 = 1 := qBracket_one (by norm_num)
  have hb2 : qBracket (2 : ℝ) 2 = 3 := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, qBracket, Real.rpow_natCast]
    norm_num
  have hb3 : qBracket (2 : ℝ) 3 = 7 := by
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, qBracket, Real.rpow_natCast]
    norm_num
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, hb1, hb2, hb3]

end MathlibExtTest.Combinatorics.Enumerative.CarlitzTypeQPolynomialsTendstoQInterpolantDivQBracket
