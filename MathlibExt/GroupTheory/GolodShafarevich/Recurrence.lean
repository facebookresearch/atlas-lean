/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# A bounded sequence satisfying the Golod–Shafarevich recurrence

This file proves the elementary analytic step of the Golod–Shafarevich inequality: if a bounded
sequence of natural numbers `b` with `b 0 = 0` and `b 1 ≥ 1` satisfies
`d * b (n + 1) + b 1 ≤ b (n + 2) + m * b n` for all `n`, with `d ≥ 1`, then `d ^ 2 < 4 * m`.

If instead `d ^ 2 ≥ 4 * m`, the roots `α ≥ β ≥ 0` of `x ^ 2 - d * x + m` are real with `α ≥ 1`,
and `c n = b (n + 1) - β * b n` satisfies `c (n + 1) ≥ α * c n + 1`, so `c n ≥ n + 1` grows
without bound, while `c n ≤ b (n + 1)` stays bounded.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GolodShafarevich

/-- **A bounded solution of the Golod–Shafarevich recurrence.** Let $(b_n)_{n \ge 0}$ be a
sequence of natural numbers with $b_n \le N$ for every $n$, for some natural number $N$, and with
$b_0 = 0$ and $b_1 \ge 1$. Let $d \ge 1$ and $m$ be natural numbers such that
$d \, b_{n+1} + b_1 \le b_{n+2} + m \, b_n$ for every natural number $n$. Then $d^2 < 4m$.

Source: proved here. -/
theorem sq_lt_four_mul_of_recurrence {b : ℕ → ℕ} {N d m : ℕ} (hb0 : b 0 = 0) (hb1 : 1 ≤ b 1)
    (hbN : ∀ n, b n ≤ N) (hd : 1 ≤ d)
    (hrec : ∀ n, d * b (n + 1) + b 1 ≤ b (n + 2) + m * b n) :
    d ^ 2 < 4 * m := by
  by_contra! h
  have hD : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 4 * m := by
    have : ((4 * m : ℕ) : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  set s := Real.sqrt ((d : ℝ) ^ 2 - 4 * m) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (d : ℝ) ^ 2 - 4 * m := Real.sq_sqrt hD
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsd : s ≤ d := by nlinarith
  set α := ((d : ℝ) + s) / 2 with hα_def
  set β := ((d : ℝ) - s) / 2 with hβ_def
  have hβ0 : 0 ≤ β := by rw [hβ_def]; linarith
  have hαβ : α * β = m := by rw [hα_def, hβ_def]; nlinarith
  have hα1 : 1 ≤ α := by
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hd1 : d = 1 := by omega
      have hm : m = 0 := by subst hd1; omega
      subst hd1 hm
      have : s = 1 := by
        rw [hs_def]
        norm_num
      rw [hα_def, this]
      norm_num
    · have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      rw [hα_def]
      linarith
  have key : ∀ n : ℕ, (n : ℝ) + 1 ≤ (b (n + 1) : ℝ) - β * b n := by
    intro n
    induction n with
    | zero =>
      simp only [hb0, Nat.cast_zero, mul_zero, sub_zero, zero_add]
      exact_mod_cast hb1
    | succ n ih =>
      have hr : (d : ℝ) * b (n + 1) + b 1 ≤ b (n + 2) + m * b n := by exact_mod_cast hrec n
      have hb1' : (1 : ℝ) ≤ b 1 := by exact_mod_cast hb1
      have hsplit : (d : ℝ) = α + β := by rw [hα_def, hβ_def]; ring
      rw [hsplit, ← hαβ] at hr
      push_cast
      nlinarith
  have h1 := key N
  have h2 : (b (N + 1) : ℝ) ≤ N := by exact_mod_cast hbN (N + 1)
  have h3 : 0 ≤ β * b N := mul_nonneg hβ0 (Nat.cast_nonneg _)
  linarith

end MathlibExt.GroupTheory.GolodShafarevich
