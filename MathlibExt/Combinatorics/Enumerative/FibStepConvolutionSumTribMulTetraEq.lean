/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionTribonacciTetranacci
import all MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Tactic.LinearCombination

/-!
# Tribonacci–tetranacci convolution as a sum weighted by powers of two

Write $T_n$ and $Q_n$ for the Fibonacci $3$-step and $4$-step numbers. The convolution
$\sum_{j=0}^{n+2} T_j Q_{n+2-j}$ equals $Q_{n+5} - T_{n+5}$ (`sum_trib_mul_tetra`). The weighted
sum $S_n = \sum_{j=0}^{n} 2^j (T_{n+1-j} - Q_{n-j})$ satisfies
$S_{n+1} = 2 S_n + T_{n+2} - Q_{n+1}$, and so does $Q_{n+5} - T_{n+5}$, because
$T_{k+4} = 2 T_{k+3} - T_k$ and $Q_{k+5} = 2 Q_{k+4} - Q_k$ for every $k \ge 0$. Both equal $1$
at $n = 0$, so they agree for every $n$.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- **Convolution of the Fibonacci 3-step and 4-step numbers as a sum weighted by powers of 2.**
Let $T_j$ and $Q_j$ be the Fibonacci $3$-step and $4$-step numbers, where the Fibonacci $k$-step
numbers start $0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative
index being $0$). For every natural number $n$,

$$\sum_{j=0}^{n+2} T_j \, Q_{n+2-j} = \sum_{j=0}^{n} 2^j \bigl(T_{n+1-j} - Q_{n-j}\bigr).$$

This is the case $m = 4$ of the paper's Theorem 12 with $n$ replaced by $n + 2$. The paper prints
$Q_{n-j}$ in place of $Q_{n+2-j}$ on the left; as printed, the identity fails at $n = 0$, where
the left side is $0$ and the right side is $1$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 13. -/
public theorem sum_trib_mul_tetra_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n + 3), fibStep 3 j * fibStep 4 (n + 2 - j) =
      ∑ j ∈ Finset.range (n + 1), 2 ^ j *
        (fibStep 3 (n + 1 - j) - fibStep 4 (n - j)) := by
  -- The weighted sum is `Q_{k+5} - T_{k+5}`: both satisfy `x_{k+1} = 2 x_k + T_{k+2} - Q_{k+1}`
  -- and equal `1` at `k = 0`.
  have key (k : ℕ) : ∑ j ∈ Finset.range (k + 1), 2 ^ j *
      (fibStep 3 (k + 1 - j) - fibStep 4 (k - j)) = fibStep 4 (k + 5) - fibStep 3 (k + 5) := by
    induction k with
    | zero => decide
    | succ k ih =>
      -- Splitting off the term `j = 0` leaves twice the previous weighted sum.
      have hpeel : ∑ j ∈ Finset.range (k + 1 + 1), 2 ^ j *
          (fibStep 3 (k + 1 + 1 - j) - fibStep 4 (k + 1 - j)) =
          2 * ∑ j ∈ Finset.range (k + 1), 2 ^ j * (fibStep 3 (k + 1 - j) - fibStep 4 (k - j)) +
            (fibStep 3 (k + 2) - fibStep 4 (k + 1)) := by
        rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.add_sub_add_right, Nat.add_sub_add_right, pow_succ]
          ring
        · rw [pow_zero, one_mul, Nat.sub_zero, Nat.sub_zero]
      have hT₅ : fibStep 3 (k + 5) = fibStep 3 (k + 2) + fibStep 3 (k + 3) + fibStep 3 (k + 4) := by
        have h := fibStep_eq_sum_prev 3 (k + 2) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
        exact h
      have hT₆ : fibStep 3 (k + 6) = fibStep 3 (k + 3) + fibStep 3 (k + 4) + fibStep 3 (k + 5) := by
        have h := fibStep_eq_sum_prev 3 (k + 3) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
        exact h
      have hQ₅ : fibStep 4 (k + 5) =
          fibStep 4 (k + 1) + fibStep 4 (k + 2) + fibStep 4 (k + 3) + fibStep 4 (k + 4) := by
        have h := fibStep_eq_sum_prev 4 (k + 1) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at h
        exact h
      have hQ₆ : fibStep 4 (k + 6) =
          fibStep 4 (k + 2) + fibStep 4 (k + 3) + fibStep 4 (k + 4) + fibStep 4 (k + 5) := by
        have h := fibStep_eq_sum_prev 4 (k + 2) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at h
        exact h
      rw [hpeel, ih]
      change 2 * (fibStep 4 (k + 5) - fibStep 3 (k + 5)) + (fibStep 3 (k + 2) - fibStep 4 (k + 1)) =
        fibStep 4 (k + 6) - fibStep 3 (k + 6)
      linear_combination hQ₅ - hQ₆ + hT₆ - hT₅
  rw [key n]
  exact sum_trib_mul_tetra (n + 2)

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
