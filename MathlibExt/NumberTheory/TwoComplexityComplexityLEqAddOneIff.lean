/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoComplexity
import MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm
import MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow
import MathlibExt.NumberTheory.TwoComplexityLowerBound

/-!
# Exact 2-complexity just above a power of two

For natural numbers $m \ge 1$ and even $n$ with $2^m < n \le 2^{m+1}$, the 2-complexity of $n$
is $m+1$ exactly when $n = 2^m + 2^t$ for some $1 \le t \le m$. The endpoint $n = 2^{m+1}$
is included by taking $t = m$.

The paper derives Corollary 2 from Proposition 3. The Lean forward direction instead uses
`logb_two_add_one_le`, an independent proof of the lower bound stated in Corollary 2, to obtain
the two-power representation. The interval fixes the larger exponent, and evenness excludes
exponent zero. The reverse direction uses the two-power complexity formula from Corollary 1.

For natural numbers $m \ge 3$ and even $n$ in the same interval, the 2-complexity is $m+2$
exactly when $n$ has one of Zhang's four exceptional forms. The forward direction uses the
$m+1$ classification to exclude sums of two powers, then uses the lower bound of Corollary 4
to exclude numbers outside the four forms. Corollary 3 gives the reverse direction.

## References

* Pengcheng Zhang, *The 2-Complexity of Even Positive Integers*, INTEGERS 24 (2024),
  Article A109, pp. 1–11, Proposition 3, Theorem 1(1), and Corollaries 1 and 2.
  <https://math.colgate.edu/~integers/vol24.html>
* In the same article: Theorem 1(2) (p. 2), Proposition 4 (pp. 7–9), and Corollaries 3 and 4.
  <https://math.colgate.edu/~integers/y109/y109.pdf>
* ATLAS: `MathlibExt.NumberTheory.TwoComplexity` (`logb_two_add_one_le` and
  `largest_exponent_of_two_pow_add_two_pow`),
  `MathlibExt.NumberTheory.TwoComplexityComplexityLPowAddPow` (`complexityL_pow_add_pow`),
  `MathlibExt.NumberTheory.TwoComplexityLowerBound` (`logb_two_add_two_le`), and
  `MathlibExt.NumberTheory.TwoComplexityComplexityLEqAddTwoOfForm`
  (`complexityL_eq_add_two_of_form`).
-/

set_option autoImplicit false

public section

namespace MathlibExt.NumberTheory.TwoComplexityWanted

private theorem lower_exponent_lt_logb_two {m n : ℕ} (hn : 2 ^ m < n) :
    (m : ℝ) < Real.logb 2 (n : ℝ) := by
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos (by norm_num) m)
    (show (2 : ℝ) ^ m < n by exact_mod_cast hn)
  simpa only [Real.logb_pow, Real.logb_self_eq_one (b := 2) (by norm_num), mul_one] using h

private theorem exists_add_one_form {m n : ℕ} (hm : 1 ≤ m) (h2n : 2 ∣ n) (hn1 : 2 ^ m < n)
    (hn2 : n ≤ 2 ^ (m + 1)) (hsum : ∃ a b : ℕ, a ≤ b ∧ n = 2 ^ a + 2 ^ b) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ n = 2 ^ m + 2 ^ t := by
  obtain ⟨a, b, hab, hn⟩ := hsum
  have hb := largest_exponent_of_two_pow_add_two_pow m n a b hab hn1 hn2 hn
  subst b
  have ha : 1 ≤ a := by
    by_contra h
    have ha : a = 0 := by omega
    have hd : 2 ∣ 2 ^ m := dvd_pow_self 2 (Nat.ne_of_gt hm)
    rw [hn, ha, pow_zero] at h2n
    omega
  exact ⟨a, ha, hab, hn.trans (add_comm _ _)⟩

/-- **Even $n$ with $2^m < n \le 2^{m+1}$ and 2-complexity $m + 1$.** Write $\|n\|_2$ for the
2-complexity of $n$. Let $m \ge 1$ and let $n$ be an even natural number with
$2^m < n \le 2^{m+1}$. Then $\|n\|_2 = m + 1$ if and only if $n = 2^m + 2^t$ for some natural
number $t$ with $1 \le t \le m$.

The case $t = m$ gives $n = 2^{m+1}$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 3 and Theorem 1. -/
theorem complexityL_eq_add_one_iff (m n : ℕ)
    (hm : 1 ≤ m) (h2n : 2 ∣ n) (hn1 : 2 ^ m < n)
    (hn2 : n ≤ 2 ^ (m + 1)) :
    complexityL 2 n = m + 1 ↔
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ n = 2 ^ m + 2 ^ t := by
  constructor
  · intro hc
    have hsum : ∃ a b : ℕ, a ≤ b ∧ n = 2 ^ a + 2 ^ b := by
      by_contra hnone
      have hbound := logb_two_add_one_le n h2n (by omega) hnone
      rw [hc, Nat.cast_add, Nat.cast_one] at hbound
      linarith only [lower_exponent_lt_logb_two hn1, hbound]
    exact exists_add_one_form hm h2n hn1 hn2 hsum
  · rintro ⟨t, ht, htm, rfl⟩
    exact complexityL_pow_add_pow 2 m t (by decide) htm ht

/-- **Even numbers in $(2^m, 2^{m+1}]$ with 2-complexity $m + 2$.** Write $\|n\|_2$ for the
2-complexity of $n$. Let $m \ge 3$ and let $n$ be an even natural number with
$2^m < n \le 2^{m+1}$. Then $\|n\|_2 = m + 2$ if and only if $n$ has one of the following
forms, where all exponents are natural numbers:
(a) $n = 2^m + 2^{m_2} + 2^{m_3}$ with $m > m_2 > m_3 \ge 1$;
(b) $n = 2^m + 2^{m_2} + 2^{m_3} + 2^{m_4}$ with $m > m_2 > m_3 > m_4 \ge 2$ and
$m + m_4 = m_2 + m_3$;
(c) $n = 2^m + 2^{m-3} + 2^{m_2} + 2^{m_2-1}$ with $m \ge m_2 + 3 \ge 6$;
(d) $n = 2^m + 2^{m-5} + 2^{m-6} + 2^{m-7}$ with $m \ge 10$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 4 and Theorem 1. -/
theorem complexityL_eq_add_two_iff (m n : ℕ)
    (hm : 3 ≤ m) (h2n : 2 ∣ n) (hn1 : 2 ^ m < n)
    (hn2 : n ≤ 2 ^ (m + 1)) :
    complexityL 2 n = m + 2 ↔ twoComplexityAddTwoForm m n := by
  refine ⟨?_, complexityL_eq_add_two_of_form m n hm h2n hn1 hn2⟩
  intro hc
  by_contra hform
  have hpow : ¬ ∃ a b : ℕ, a ≤ b ∧ n = 2 ^ a + 2 ^ b := by
    intro hsum
    have hm1 : 1 ≤ m := by omega
    have hone := (complexityL_eq_add_one_iff m n hm1 h2n hn1 hn2).mpr
      (exists_add_one_form hm1 h2n hn1 hn2 hsum)
    omega
  have hbound := logb_two_add_two_le m n h2n (by omega) hn1 hn2 hpow hform
  rw [hc, Nat.cast_add, Nat.cast_ofNat] at hbound
  linarith only [lower_exponent_lt_logb_two hn1, hbound]

end MathlibExt.NumberTheory.TwoComplexityWanted
