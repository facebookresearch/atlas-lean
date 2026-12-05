/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BinomialExpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for binomial expectations of monotone functions

* The generating function: at `x = 1` the binomial weights sum to `1`, and for two trials
  `E[x^X] = (1 - p + p x)^2`.
* Abel summation for one trial: `E[h(X)] = h 0 + (h 1 - h 0) p`.
* The mean `E[X] = 3 p` of `Bin(3, p)` increases strictly in `p ∈ [0, 1]`, and so does the
  probability `P(X ≥ 1)` of at least one success.
* The probability `P(X ≥ 2)` of at least two successes among three trials is monotone in
  `p ∈ [0, 1]`.
* For one trial, the derivative of `p ↦ E[h(X)] = (1 - p) h 0 + p h 1` is `h 1 - h 0`.
* The derivative of `p ↦ P(X ≥ 1)` for two trials is positive at `p = 1 / 2`.
* A boundary probe: for a constant `h` the expectation is constant, so the hypothesis `h 0 < h n`
  of the strict statements cannot be dropped.
-/

namespace MathlibExtTest.Probability.Distributions.BinomialExpectation

open Finset ProbabilityTheory

example (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * 1 ^ j = 1 := by
  simpa using sum_binomial_mul_pow n p 1

example (p x : ℝ) :
    ∑ j ∈ range 3, ((2 : ℕ).choose j : ℝ) * p ^ j * (1 - p) ^ (2 - j) * x ^ j =
      (1 - p + p * x) ^ 2 :=
  sum_binomial_mul_pow 2 p x

example (h : ℕ → ℝ) (p : ℝ) :
    ∑ j ∈ range 2, ((1 : ℕ).choose j : ℝ) * p ^ j * (1 - p) ^ (1 - j) * h j =
      h 0 + (h 1 - h 0) * p := by
  rw [sum_binomial_mul_eq_add_sum_binomTail]
  simp [binomTail]

-- The mean of `Bin(3, p)` increases strictly in `p`.
example : StrictMonoOn
    (fun q : ℝ => ∑ j ∈ range 4, ((3 : ℕ).choose j : ℝ) * q ^ j * (1 - q) ^ (3 - j) * (j : ℝ))
    (Set.Icc 0 1) :=
  strictMonoOn_sum_binomial_mul (n := 3) (h := fun j => (j : ℝ))
    (fun k _ => by push_cast; linarith) (by norm_num)

-- The probability of at least one success among three trials increases strictly in `p`.
example : StrictMonoOn
    (fun q : ℝ => ∑ j ∈ range 4, ((3 : ℕ).choose j : ℝ) * q ^ j * (1 - q) ^ (3 - j) *
      (if 1 ≤ j then 1 else 0))
    (Set.Icc 0 1) :=
  strictMonoOn_sum_binomial_mul (n := 3) (h := fun j => if 1 ≤ j then (1 : ℝ) else 0)
    (fun k _ => by split_ifs <;> norm_num; omega) (by norm_num)

-- The probability of at least two successes among three trials is monotone in `p`.
example : MonotoneOn
    (fun q : ℝ => ∑ j ∈ range 4, ((3 : ℕ).choose j : ℝ) * q ^ j * (1 - q) ^ (3 - j) *
      (if 2 ≤ j then 1 else 0))
    (Set.Icc 0 1) :=
  monotoneOn_sum_binomial_mul (n := 3) (h := fun j => if 2 ≤ j then (1 : ℝ) else 0)
    (fun k _ => by split_ifs <;> norm_num; omega)

-- For one trial, the derivative of `E[h(X)]` in `p` is `h 1 - h 0`.
example (h : ℕ → ℝ) (p : ℝ) :
    HasDerivAt (fun q => ∑ j ∈ range 2, ((1 : ℕ).choose j : ℝ) * q ^ j * (1 - q) ^ (1 - j) * h j)
      (h 1 - h 0) p := by
  simpa using hasDerivAt_sum_binomial_mul 1 h p

-- The derivative of `p ↦ P(X ≥ 1)`, two trials, at `p = 1 / 2`.
example : 0 < ∑ k ∈ range 2,
    ((if 1 ≤ k + 1 then (1 : ℝ) else 0) - (if 1 ≤ k then (1 : ℝ) else 0)) *
      ((2 : ℕ) * (((2 : ℕ) - 1).choose k : ℝ) * (1 / 2 : ℝ) ^ k *
        (1 - 1 / 2) ^ ((2 : ℕ) - 1 - k)) :=
  sum_sub_mul_binomial_pos (n := 2) (h := fun j => if 1 ≤ j then (1 : ℝ) else 0)
    (fun k _ => by split_ifs <;> norm_num; omega) (by norm_num) (by norm_num) (by norm_num)

-- A constant function has a constant expectation (the binomial weights sum to one), so it is not
-- strictly increasing in `p`.
example (n : ℕ) (p q : ℝ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * 5 =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j) * 5 := by
  rw [sum_binomial_mul_eq_add_sum_binomTail, sum_binomial_mul_eq_add_sum_binomTail]
  simp

end MathlibExtTest.Probability.Distributions.BinomialExpectation
