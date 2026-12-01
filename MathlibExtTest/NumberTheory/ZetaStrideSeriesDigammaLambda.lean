/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ZetaStrideSeriesDigammaLambda

namespace MetaMathlibExt.ZetaStrideSeriesDigammaLambdaTest

open Filter Topology

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (2 * ((n : ℝ) + 1) + q) /
          (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q)) *
            strideSignedSum q t (n + 1) : ℝ) : ℂ))
      atTop (𝓝 ((∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 + a + 1 + q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 + a + 1) / (2 * q)))) / (2 * q) +
        (∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
          (Complex.digamma (((n : ℂ) + 1 - a - 1 + 2 * q) / (2 * q)) -
            Complex.digamma (((n : ℂ) + 1 - a - 1 + q) / (2 * q)))) / (2 * q))) :=
  tendsto_strideSignedSum_digamma q t hq ht a ha ha'

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N,
        (2 * ((n : ℝ) + 1) + q) /
          (2 * (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q))) *
            (strideAlternatingSum q t (n + 1) + (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)) :
          ℝ) : ℂ))
      atTop (𝓝 ((∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) + a + q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) + a) / (2 * q)))) / (2 * q) +
        (∑' n : ℕ, 1 / (2 * ((n : ℂ) + 1) - 1) ^ t *
          (Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + 2 * q) / (2 * q)) -
            Complex.digamma ((2 * ((n : ℂ) + 1) - a - 2 + q) / (2 * q)))) / (2 * q))) :=
  tendsto_strideSums_digamma_odd q t hq ht a ha ha'

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (2 * ((n : ℝ) + 1) + q) / (2 * (((n : ℝ) + 1) * ((n : ℝ) + 1 + q))) *
          (strideAlternatingSum q t (n + 1) + (-1 : ℝ) ^ n * strideSignedSum q t (n + 1)))
      atTop (𝓝 (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ (t + 1))) :=
  tendsto_strideSums_dirichletLambda q t hq ht

example (q t p : ℕ) (hq : 0 < q) (ht : 0 < t) (hp : Even p) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (((n : ℝ) + 1) ^ (p + 1) + ((n : ℝ) + 1 + q) ^ (p + 1)) /
          (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) ^ (p + 1) * strideSignedSum q t (n + 1))
      atTop (𝓝 (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (p + t + 1))) :=
  tendsto_strideSignedSum_dirichletEta_add q t p hq ht hp

-- Independent finite-prefix regression for the odd projection at `q = t = 1`, `a = -1`:
-- the `n = 0` and `n = 1` combined summands are `3 / 2` and `-5 / 6`, giving prefix `2 / 3`.
example :
    let term : ℕ → ℝ := fun n =>
      (2 * ((n : ℝ) + 1) + (1 : ℕ)) /
        (2 * (((n : ℝ) + 1 + (-1 : ℝ) + 1) * ((n : ℝ) + 1 - (-1 : ℝ) - 1 + (1 : ℕ)))) *
        (strideAlternatingSum 1 1 (n + 1) + (-1 : ℝ) ^ n * strideSignedSum 1 1 (n + 1))
    term 0 = 3 / 2 ∧ term 1 = -5 / 6 ∧ ∑ n ∈ Finset.range 2, term n = 2 / 3 := by
  intro term
  have ha1 : strideAlternatingSum 1 1 1 = 1 := by
    simpa using strideAlternatingSum_of_le (q := 1) (t := 1) (n := 1) one_pos le_rfl
  have hs1 : strideSignedSum 1 1 1 = 1 := by
    simpa using strideSignedSum_of_le (q := 1) (t := 1) (n := 1) one_pos le_rfl
  have ha2 : strideAlternatingSum 1 1 2 = -1 / 2 := by
    have h := strideAlternatingSum_add (q := 1) (t := 1) (n := 1) one_pos one_pos
    rw [ha1] at h
    norm_num at h ⊢
    linarith
  have hs2 : strideSignedSum 1 1 2 = 3 / 2 := by
    have h := strideSignedSum_add (q := 1) (t := 1) (n := 1) one_pos one_pos
    rw [hs1] at h
    norm_num at h ⊢
    linarith
  have ht0 : term 0 = 3 / 2 := by
    simp only [term, Nat.cast_zero, Nat.cast_one, zero_add, pow_zero, one_mul, ha1, hs1]
    norm_num
  have ht1 : term 1 = -5 / 6 := by
    simp only [term, Nat.cast_one, pow_one, ha2, hs2]
    norm_num
  refine ⟨ht0, ht1, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, ht0, ht1]
  norm_num

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    ¬ Summable (fun n : ℕ => ‖(-1 : ℝ) ^ n * (2 * ((n : ℝ) + 1) + q) /
      (((n : ℝ) + 1 + a + 1) * ((n : ℝ) + 1 - a - 1 + q)) *
        strideSignedSum q t (n + 1)‖) :=
  not_summable_norm_strideSignedSum_digamma q t hq ht a ha ha'

example (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (a : ℝ) (ha : -1 ≤ a) (ha' : a < 1) :
    Summable (fun n : ℕ => ‖(-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
      (Complex.digamma (((n : ℂ) + 1 + a + 1 + q) / (2 * q)) -
        Complex.digamma (((n : ℂ) + 1 + a + 1) / (2 * q)))‖) ∧
    Summable (fun n : ℕ => ‖(-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ t *
      (Complex.digamma (((n : ℂ) + 1 - a - 1 + 2 * q) / (2 * q)) -
        Complex.digamma (((n : ℂ) + 1 - a - 1 + q) / (2 * q)))‖) :=
  summable_norm_strideSignedSum_digamma_rhs q t hq ht a ha ha'

end MetaMathlibExt.ZetaStrideSeriesDigammaLambdaTest
