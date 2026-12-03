/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.Enumerative.GeneralizedLeonardoLogBehavior
import MathlibExt.NumberTheory.HyperLeonardoHyperFibonacci

/-!
# Tests for log-convexity of the roots of generalized Leonardo numbers

The first triple for $k = 1$ is $(109, 177, 287)$. Raising both sides to the positive power $495$
reduces the comparison to $177^{99} \le 109^{55} 287^{45}$.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.GeneralizedLeonardoRootLogConvex

open MetaMathlibExt

-- The order-zero case of the hyper-Leonardo identity computes the triple from Fibonacci numbers.
example : ((genLeonardo 1 10 : ℝ) ^ (1 / 10 : ℝ)) ^ 2 ≤
    (genLeonardo 1 9 : ℝ) ^ (1 / 9 : ℝ) * (genLeonardo 1 11 : ℝ) ^ (1 / 11 : ℝ) := by
  have h (j : ℕ) := hyperLeonardo_eq_hyperFibonacci 0 j
  simp only [hyperLeonardo_zero, hyperFibonacci_zero, add_zero, Nat.choose_zero_right,
    Nat.cast_one] at h
  have h₉ : genLeonardo 1 9 = 109 := by rw [h]; norm_num [show Nat.fib 10 = 55 by decide]
  have h₁₀ : genLeonardo 1 10 = 177 := by rw [h]; norm_num [show Nat.fib 11 = 89 by decide]
  have h₁₁ : genLeonardo 1 11 = 287 := by rw [h]; norm_num [show Nat.fib 12 = 144 by decide]
  rw [h₉, h₁₀, h₁₁]
  push_cast
  have hpow : (177 : ℝ) ^ 99 ≤ (109 : ℝ) ^ 55 * (287 : ℝ) ^ 45 := by norm_num
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  norm_num
  linarith only [hlog]

-- Check the public statement at the first eligible center index.
example : ((genLeonardo 1 10 : ℝ) ^ (1 / 10 : ℝ)) ^ 2 ≤
    (genLeonardo 1 9 : ℝ) ^ (1 / 9 : ℝ) * (genLeonardo 1 11 : ℝ) ^ (1 / 11 : ℝ) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd] using
    genLeonardo_rpow_inv_logConvex 1 le_rfl 10 le_rfl

end MathlibExtTest.Combinatorics.Enumerative.GeneralizedLeonardoRootLogConvex
