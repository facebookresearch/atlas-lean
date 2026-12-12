/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Digit blocks and borrowing

The lowest $k$ digits can be separated without carries. Borrowing across their boundary
replaces the digits of $t-1$ by their complements in a block of width $k$, including padding.

## References

* K. G. Hare, S. Laishram and T. Stoll, *The sum of digits of n and n²*, Proposition 2.1,
  (9)–(10), p. 3, [arXiv:1001.4170v1](https://arxiv.org/abs/1001.4170v1).
-/

namespace Nat

private lemma low {b r : ℕ} (hb : 1 < b) (hr : r < b) (q : ℕ) :
    (b.digits (r + b * q)).sum = r + (b.digits q).sum := by
  by_cases H : r ≠ 0 ∨ q ≠ 0
  · simp [digits_add b hb r q hr H]
  · push Not at H; simp [H.1, H.2]

private lemma step_sum {b : ℕ} (hb : 1 < b) (x : ℕ) :
    (b.digits x).sum = x % b + (b.digits (x / b)).sum := by
  simpa only [mod_add_div] using low hb (mod_lt x (by omega)) (x / b)

/-- **Noninterfering digit blocks.** Let $b\ge2$ be an integer base and let $s_b(n)$ denote the
sum of the base-$b$ digits of a natural number $n$. For natural numbers $a,k,t$ with $t<b^k$,
$s_b(ab^k+t)=s_b(a)+s_b(t)$.

Source: K. G. Hare, S. Laishram and T. Stoll, *The sum of digits of n and n²*, Proposition 2.1
(9), p. 3, [arXiv:1001.4170v1](https://arxiv.org/abs/1001.4170v1), which gives the formula for
$a,k\ge1$ and $1\le t<b^k$; the cases $a=0$ and $t=0$ (the latter including every $k=0$ case)
are derived here. -/
public theorem sum_digits_block_add {b : ℕ} (hb : 1 < b) (a k t : ℕ) (ht : t < b ^ k) :
    (b.digits (a * b ^ k + t)).sum = (b.digits a).sum + (b.digits t).sum := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this]
  | succ k ih =>
    have hq : t / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by simpa [pow_succ] using ht)
    have he : a * b ^ (k + 1) + t = t % b + b * (a * b ^ k + t / b) := by
      rw [pow_succ]; nlinarith only [mod_add_div t b]
    rw [he, low hb (mod_lt _ (by omega)), ih _ hq, step_sum hb t]; omega

private lemma complement {b : ℕ} (hb : 1 < b) (k t : ℕ) (ht : t < b ^ k) :
    (b.digits (b ^ k - 1 - t)).sum + (b.digits t).sum = (b - 1) * k := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this]
  | succ k ih =>
    have hr : t % b < b := mod_lt _ (by omega)
    have hq : t / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by simpa [pow_succ] using ht)
    have hrest : b ^ k - 1 - t / b + t / b + 1 = b ^ k := by omega
    have he : b ^ (k + 1) - 1 - t = b - 1 - t % b + b * (b ^ k - 1 - t / b) := by
      rw [pow_succ']; have H := congrArg (b * ·) hrest
      simp only [Nat.mul_add, mul_one] at H
      have := mod_add_div t b; omega
    rw [he, low hb (by omega), step_sum hb t, Nat.mul_succ]
    have := ih (t / b) hq; omega

/-- **Subtraction across a digit-block boundary.** Let $b\ge2$ be an integer base and let
$s_b(n)$ denote the sum of the base-$b$ digits of a natural number $n$. For natural numbers
$a,k,t$ with $a>0$ and $1\le t\le b^k$, $s_b(ab^k-t)+s_b(t-1)=s_b(a-1)+(b-1)k$.

Source: K. G. Hare, S. Laishram and T. Stoll, *The sum of digits of n and n²*, Proposition 2.1
(10), p. 3, [arXiv:1001.4170v1](https://arxiv.org/abs/1001.4170v1); the endpoint $t=b^k$ is derived here. -/
public theorem sum_digits_block_sub {b : ℕ} (hb : 1 < b) (a k t : ℕ) (ha : 0 < a)
    (ht : 0 < t) (hle : t ≤ b ^ k) :
    (b.digits (a * b ^ k - t)).sum + (b.digits (t - 1)).sum =
      (b.digits (a - 1)).sum + (b - 1) * k := by
  obtain ⟨a, rfl⟩ := exists_eq_succ_of_ne_zero ha.ne'
  have he : (a+1) * b ^ k - t = a * b ^ k + (b ^ k - t) := by rw [succ_mul]; omega
  rw [he, sum_digits_block_add hb _ _ _ (by omega), show a.succ - 1 = a by omega,
    add_assoc, Nat.add_left_cancel_iff]
  have hc := complement hb k (t-1) (by omega)
  rwa [show b ^ k - 1 - (t-1) = b ^ k - t by omega] at hc

/-- **Digit sum of multiples of $b^k-1$.** Let $b\ge2$ be an integer base and let $s_b(n)$
denote the sum of the base-$b$ digits of a natural number $n$. For natural numbers $k,t$ with
$1\le t\le b^k$, $s_b((b^k-1)t)=(b-1)k$.

Source: K. G. Hare, S. Laishram and T. Stoll, *The sum of digits of n and n²*, Proposition 2.1
(10), p. 3, [arXiv:1001.4170v1](https://arxiv.org/abs/1001.4170v1), applied with $a=t$; the endpoint $t=b^k$ is derived here. -/
public theorem sum_digits_mul_pow_sub_one {b : ℕ} (hb : 1 < b) (k t : ℕ) (ht : 0 < t)
    (hle : t ≤ b ^ k) : (b.digits ((b ^ k - 1) * t)).sum = (b-1)*k := by
  have h := sum_digits_block_sub hb t k t ht ht hle
  rw [Nat.sub_mul, one_mul, Nat.mul_comm (b^k) t]; omega

end Nat
