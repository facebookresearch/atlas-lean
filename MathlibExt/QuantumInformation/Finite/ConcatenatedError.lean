/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic error reduction under concatenation

Given a quadratic upper bound on the error after one level of concatenation, iteration
squares the scaled error at each level. This is the arithmetic step in Ronald de Wolf,
*Quantum Computing: Lecture Notes*, §21.6, https://arxiv.org/abs/1907.09415v6.
No noise model or one-level error estimate is assumed beyond the stated recurrence.
-/

namespace MathlibExt.QuantumInformation

/-- For $0 < c$, the error after `k` levels is at most $(c \, p(0))^{2^k} / c$ when every level has
nonnegative error and the next error is at most `c` times the square of the last. -/
public theorem concatenatedError_le {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hstep : ∀ j, p (j + 1) ≤ c * p j ^ 2) (k : ℕ) :
    p k ≤ (c * p 0) ^ (2 ^ k) / c := by
  apply (le_div_iff₀ hc).2
  rw [mul_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      c * p (k + 1) ≤ c * (c * p k ^ 2) := mul_le_mul_of_nonneg_left (hstep k) hc.le
      _ = (c * p k) ^ 2 := by ring
      _ ≤ ((c * p 0) ^ (2 ^ k)) ^ 2 := by gcongr; exact mul_nonneg hc.le (hp k)
      _ = (c * p 0) ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ 2 k]

/-- Below threshold, the target error is reached after the stated number of levels: if every level
has nonnegative error, the next error is at most `c` times the square of the last,
$0 < c \, p(0) < 1$ and $0 < c \, \varepsilon < 1$, then $p(k) \le \varepsilon$ whenever
$\log_2\bigl(\log(c \, \varepsilon) / \log(c \, p(0))\bigr) \le k$. The positive scaled starting
error forces $0 < c$. The logarithmic expression is used only when both scaled errors are strictly
between zero and one, so both logarithms are negative. -/
public theorem concatenatedError_le_of_depth {c ε : ℝ} {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hstep : ∀ j, p (j + 1) ≤ c * p j ^ 2)
    (hp₀ : 0 < c * p 0) (hp₁ : c * p 0 < 1) (hε₀ : 0 < c * ε) (hε₁ : c * ε < 1)
    {k : ℕ} (hk : Real.logb 2 (Real.log (c * ε) / Real.log (c * p 0)) ≤ k) : p k ≤ ε := by
  have hc : 0 < c := lt_of_not_ge fun h => hp₀.not_ge (mul_nonpos_of_nonpos_of_nonneg h (hp 0))
  have hlog := Real.log_neg hp₀ hp₁
  have hratio := div_pos_of_neg_of_neg (Real.log_neg hε₀ hε₁) hlog
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hratio).1 hk
  rw [Real.rpow_natCast] at hpow
  apply (concatenatedError_le hc hp hstep k).trans
  apply (div_le_iff₀ hc).2
  rw [mul_comm ε c, ← Real.log_le_log_iff (pow_pos hp₀ _) hε₀, Real.log_pow]
  push_cast
  exact (div_le_iff_of_neg hlog).1 hpow

/-- If $0 < c$, every level has nonnegative error, the next error is at most `c` times the square of
the last, and $p(0) = 0$, then $p(k) = 0$ for every $k$. -/
public theorem concatenatedError_eq_zero {c : ℝ} (hc : 0 < c) {p : ℕ → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hstep : ∀ j, p (j + 1) ≤ c * p j ^ 2) (h₀ : p 0 = 0)
    (k : ℕ) : p k = 0 := by
  apply le_antisymm _ (hp k)
  simpa [h₀, Nat.ne_of_gt (Nat.two_pow_pos k)] using concatenatedError_le hc hp hstep k

/-- If $0 < c$, $c\,p < 1$ and $1/c \le \varepsilon$, then $p \le \varepsilon$: at a target error at
least $1/c$, no concatenation is needed below threshold. -/
public theorem concatenatedError_initial_le {c p ε : ℝ} (hc : 0 < c) (h : c * p < 1)
    (hε : 1 / c ≤ ε) : p ≤ ε :=
  ((lt_div_iff₀ hc).2 (by simpa [mul_comm] using h)).le.trans hε

end MathlibExt.QuantumInformation
