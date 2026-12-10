/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# Numerical estimates for the Park–Pham iteration

The per-round error terms of the iteration in B. Park and J. Vondrák, *A simple proof of the
non-uniform Kahn–Kalai conjecture* (arXiv:2306.12576v1), §2.3, p. 6, with `L = 6`, and the
elementary inequalities that turn their bound into `p ≤ 6 q log₂(2ℓ)`.
-/

@[expose] public section

namespace KahnKalai

open Finset

/-- **Error term of one round.** For naturals $L$ and $i$,
$s_L(i) = \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} L^{-j}$. -/
noncomputable def sTerm (L i : ℕ) : ℝ :=
  ∑ j ∈ Icc (2 ^ i) (2 ^ (i + 1) - 1), ((2 ^ (i + 1) - 1).choose j : ℝ) / (L : ℝ) ^ j

/-- **Total error of `k` rounds.** $\sigma_L(k) = \sum_{i < k} s_L(i)$, where
$s_L(i) = \sum_{j = 2^i}^{2^{i+1} - 1} \binom{2^{i+1} - 1}{j} L^{-j}$. -/
noncomputable def sigma (L k : ℕ) : ℝ :=
  ∑ i ∈ range k, sTerm L i

/-- Each round's error term is nonnegative. -/
theorem sTerm_nonneg (L i : ℕ) : 0 ≤ sTerm L i := by
  sorry

/-- **The total error for `L = 6` is at most `1 / 2`.** -/
theorem sigma_six_le_half (k : ℕ) : sigma 6 k ≤ 1 / 2 := by
  sorry

/-- **Bernoulli's inequality, in the form used for the sampling probability.**
For $q \in [0, 1]$, $1 - (1 - q)^n \le n q$. -/
theorem one_sub_one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    1 - (1 - q) ^ n ≤ n * q := by
  sorry

/-- For $q \in [0, 1]$ and a natural $L$, $L q (1 - q)^L \le 1 - (1 - q)^L$. -/
theorem mul_mul_one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L : ℕ) :
    L * q * (1 - q) ^ L ≤ 1 - (1 - q) ^ L := by
  sorry

/-- For `1 ≤ r`, the set sizes up to `r` are at most `2 ^ (⌊log₂ r⌋ + 1) - 1`. -/
theorem le_two_pow_log_succ_sub_one {r : ℕ} (hr : 1 ≤ r) :
    r ≤ 2 ^ (Nat.log 2 r + 1) - 1 := by
  sorry

/-- For `1 ≤ r`, $\lfloor \log_2 r \rfloor + 1 \le \log_2 (2 r)$. -/
theorem log_succ_le_logb {r : ℕ} (hr : 1 ≤ r) :
    ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * r) := by
  sorry

end KahnKalai
