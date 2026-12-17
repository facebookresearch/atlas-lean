/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Coefficients
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Binomial ratios of the Lagrange coefficients

The summands `termCoeff (k + 1 - α) m r t` of the Lagrange formula are rational multiples of
$\binom{k+1}{t}\binom{2t+k}{t-1}$, the hypergeometric term of the formula of Guo, Jin, Sun and
Weng. This file computes the multipliers as products of falling factorials.

## Main results

* `choose_mul_descFactorial_eq`: $\binom{p+q}{p}(P+Q)_{(P+Q)-(p+q)} =
  \binom{P+Q}{P}\,P_{P-p}\,Q_{Q-q}$ for $p \le P$, $q \le Q$.
* `termCoeff_mul_eq`: the multiplier of `termCoeff (k + 1 - α) m r t`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

/-- **Ratio of two binomial coefficients.** For $p \le P$ and $q \le Q$,
$$\binom{p+q}{p}\,(P+Q)_{(P+Q)-(p+q)} = \binom{P+Q}{P}\,(P)_{P-p}\,(Q)_{Q-q},$$
with $(x)_j$ the falling factorial `Nat.descFactorial`: both sides are $(P+Q)!/(p!\,q!)$. -/
private theorem choose_mul_descFactorial_eq {p q P Q : ℕ} (hp : p ≤ P) (hq : q ≤ Q) :
    (p + q).choose p * (P + Q).descFactorial (P + Q - (p + q)) =
      (P + Q).choose P * P.descFactorial (P - p) * Q.descFactorial (Q - q) := by
  have hpos : 0 < p.factorial * q.factorial := Nat.mul_pos p.factorial_pos q.factorial_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : (P + Q - (P + Q - (p + q))) = p + q := by omega
  have e1 := Nat.factorial_mul_descFactorial (show P + Q - (p + q) ≤ P + Q by omega)
  have e2 := Nat.factorial_mul_descFactorial (show P - p ≤ P by omega)
  have e3 := Nat.factorial_mul_descFactorial (show Q - q ≤ Q by omega)
  rw [h1] at e1
  rw [show P - (P - p) = p by omega] at e2
  rw [show Q - (Q - q) = q by omega] at e3
  have c1 := Nat.choose_mul_factorial_mul_factorial (show p ≤ p + q by omega)
  have c2 := Nat.choose_mul_factorial_mul_factorial (show P ≤ P + Q by omega)
  rw [Nat.add_sub_cancel_left] at c1
  rw [Nat.add_sub_cancel_left] at c2
  calc (p + q).choose p * (P + Q).descFactorial (P + Q - (p + q)) * (p.factorial * q.factorial)
      = ((p + q).choose p * p.factorial * q.factorial) *
          (P + Q).descFactorial (P + Q - (p + q)) := by ring
    _ = (P + Q).factorial := by rw [c1, e1]
    _ = (P + Q).choose P * P.factorial * Q.factorial := c2.symm
    _ = (P + Q).choose P * (p.factorial * P.descFactorial (P - p)) *
          (q.factorial * Q.descFactorial (Q - q)) := by rw [e2, e3]
    _ = (P + Q).choose P * P.descFactorial (P - p) * Q.descFactorial (Q - q) *
          (p.factorial * q.factorial) := by ring

/-- The first factor: $\binom{K}{t}(k+1)_\alpha = \binom{k+1}{t}(k+1-t)_\alpha$ for
$K = k + 1 - \alpha$ and $t \le k + 1$. -/
private theorem choose_mul_descFactorial_first {k α t : ℕ} (hα : α ≤ k + 1) (ht : t ≤ k + 1) :
    (k + 1 - α).choose t * (k + 1).descFactorial α =
      (k + 1).choose t * (k + 1 - t).descFactorial α := by
  by_cases htK : t ≤ k + 1 - α
  · have h := choose_mul_descFactorial_eq (p := t) (q := k + 1 - α - t) (P := t)
      (Q := k + 1 - t) le_rfl (by omega)
    rw [show t + (k + 1 - α - t) = k + 1 - α by omega, show t + (k + 1 - t) = k + 1 by omega,
      show k + 1 - (k + 1 - α) = α by omega, Nat.sub_self, Nat.descFactorial_zero, mul_one,
      show k + 1 - t - (k + 1 - α - t) = α by omega] at h
    exact h
  · rw [Nat.choose_eq_zero_of_lt (show k + 1 - α < t by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr (show k + 1 - t < α by omega)]
    simp

/-- The second factor, first part. -/
private theorem choose_mul_descFactorial_second {k α m r t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t)
    (hr : r ≤ α + 1) (hα : α ≤ k) :
    ((k + 1 - α + t + r - 1) + (t - m)).choose (k + 1 - α + t + r - 1) *
        (2 * t + k).descFactorial (α + m - r) =
      (2 * t + k).choose (t - 1) * (t - 1).descFactorial (m - 1) *
        (t + k + 1).descFactorial (α + 1 - r) := by
  have h := choose_mul_descFactorial_eq (p := t - m) (q := k + 1 - α + t + r - 1) (P := t - 1)
    (Q := t + k + 1) (by omega) (by omega)
  rw [show t - 1 + (t + k + 1) = 2 * t + k by omega,
    show 2 * t + k - (t - m + (k + 1 - α + t + r - 1)) = α + m - r by omega,
    show t - 1 - (t - m) = m - 1 by omega,
    show t + k + 1 - (k + 1 - α + t + r - 1) = α + 1 - r by omega] at h
  rw [← h, Nat.choose_symm_add, Nat.add_comm (k + 1 - α + t + r - 1) (t - m)]

/-- The second factor, second part. -/
private theorem choose_mul_descFactorial_third {k α m r t : ℕ} (hmt : m + 1 ≤ t) (hr : r ≤ α)
    (hα : α ≤ k) :
    ((k + 1 - α + t + r) + (t - m - 1)).choose (k + 1 - α + t + r) *
        (2 * t + k).descFactorial (α + m - r) =
      (2 * t + k).choose (t - 1) * (t - 1).descFactorial m *
        (t + k + 1).descFactorial (α - r) := by
  have h := choose_mul_descFactorial_eq (p := t - m - 1) (q := k + 1 - α + t + r) (P := t - 1)
    (Q := t + k + 1) (by omega) (by omega)
  rw [show t - 1 + (t + k + 1) = 2 * t + k by omega,
    show 2 * t + k - (t - m - 1 + (k + 1 - α + t + r)) = α + m - r by omega,
    show t - 1 - (t - m - 1) = m by omega,
    show t + k + 1 - (k + 1 - α + t + r) = α - r by omega] at h
  rw [← h, Nat.choose_symm_add, Nat.add_comm (k + 1 - α + t + r) (t - m - 1)]

/-- **The multiplier of a Lagrange summand.** For $\alpha \le k$, $r \le \alpha$ and
$1 \le t \le k + 1$, with $K = k + 1 - \alpha$ and $\delta = \alpha + m - r$,
$$c_{K,m,r}(t)\,(k+1)_\alpha\,(2t+k)_\delta = \binom{k+1}{t}\binom{2t+k}{t-1}(k+1-t)_\alpha
\bigl(m\,(t-1)_{m-1}(t+k+1)_{\alpha+1-r} + r\,(t-1)_m(t+k+1)_{\alpha-r}\bigr).$$ -/
private theorem termCoeff_mul_eq {k α m r t : ℕ} (hα : α ≤ k) (hr : r ≤ α) (ht1 : 1 ≤ t)
    (htk : t ≤ k + 1) :
    termCoeff (k + 1 - α) m r t * ((k + 1).descFactorial α : ℚ) *
        ((2 * t + k).descFactorial (α + m - r) : ℚ) =
      ((k + 1).choose t : ℚ) * ((2 * t + k).choose (t - 1) : ℚ) *
        ((k + 1 - t).descFactorial α : ℚ) *
        ((m : ℚ) * ((t - 1).descFactorial (m - 1) : ℚ) *
            ((t + k + 1).descFactorial (α + 1 - r) : ℚ) +
          (r : ℚ) * ((t - 1).descFactorial m : ℚ) * ((t + k + 1).descFactorial (α - r) : ℚ)) := by
  have h1 : ((k + 1 - α).choose t : ℚ) * ((k + 1).descFactorial α : ℚ) =
      ((k + 1).choose t : ℚ) * ((k + 1 - t).descFactorial α : ℚ) := by
    exact_mod_cast choose_mul_descFactorial_first (by omega) htk
  have h2 : (m : ℚ) * (if m ≤ t then
        ((((k + 1 - α + t + r - 1) + (t - m)).choose (k + 1 - α + t + r - 1) : ℕ) : ℚ) else 0) *
        ((2 * t + k).descFactorial (α + m - r) : ℚ) =
      ((2 * t + k).choose (t - 1) : ℚ) * ((m : ℚ) * ((t - 1).descFactorial (m - 1) : ℚ) *
        ((t + k + 1).descFactorial (α + 1 - r) : ℚ)) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    by_cases hmt : m ≤ t
    · rw [ite_eq_left hmt]
      have := choose_mul_descFactorial_second (k := k) (α := α) (r := r) hm hmt (by omega) hα
      have hq : ((((k + 1 - α + t + r - 1) + (t - m)).choose (k + 1 - α + t + r - 1) : ℕ) : ℚ) *
          ((2 * t + k).descFactorial (α + m - r) : ℚ) =
          ((2 * t + k).choose (t - 1) : ℚ) * ((t - 1).descFactorial (m - 1) : ℚ) *
            ((t + k + 1).descFactorial (α + 1 - r) : ℚ) := by exact_mod_cast this
      linear_combination (m : ℚ) * hq
    · rw [ite_eq_right hmt, Nat.descFactorial_eq_zero_iff_lt.mpr (show t - 1 < m - 1 by omega)]
      simp
  have h3 : (r : ℚ) * (if m + 1 ≤ t then
        ((((k + 1 - α + t + r) + (t - m - 1)).choose (k + 1 - α + t + r) : ℕ) : ℚ) else 0) *
        ((2 * t + k).descFactorial (α + m - r) : ℚ) =
      ((2 * t + k).choose (t - 1) : ℚ) * ((r : ℚ) * ((t - 1).descFactorial m : ℚ) *
        ((t + k + 1).descFactorial (α - r) : ℚ)) := by
    by_cases hmt : m + 1 ≤ t
    · rw [ite_eq_left hmt]
      have := choose_mul_descFactorial_third (k := k) (α := α) (m := m) (r := r) hmt hr hα
      have hq : ((((k + 1 - α + t + r) + (t - m - 1)).choose (k + 1 - α + t + r) : ℕ) : ℚ) *
          ((2 * t + k).descFactorial (α + m - r) : ℚ) =
          ((2 * t + k).choose (t - 1) : ℚ) * ((t - 1).descFactorial m : ℚ) *
            ((t + k + 1).descFactorial (α - r) : ℚ) := by exact_mod_cast this
      linear_combination (r : ℚ) * hq
    · rw [ite_eq_right hmt, Nat.descFactorial_eq_zero_iff_lt.mpr (show t - 1 < m by omega)]
      simp
  rw [termCoeff]
  linear_combination
    ((k + 1 - α).choose t : ℚ) * ((k + 1).descFactorial α : ℚ) * h2 +
      ((k + 1 - α).choose t : ℚ) * ((k + 1).descFactorial α : ℚ) * h3 +
      ((2 * t + k).choose (t - 1) : ℚ) *
        ((m : ℚ) * ((t - 1).descFactorial (m - 1) : ℚ) *
            ((t + k + 1).descFactorial (α + 1 - r) : ℚ) +
          (r : ℚ) * ((t - 1).descFactorial m : ℚ) * ((t + k + 1).descFactorial (α - r) : ℚ)) *
        h1

/-- **The falling factorial as a product: $(a)_b = \prod_{i<b}(a - i)$ in `ℚ`.**

Source: derived here. -/
theorem descFactorial_cast (a b : ℕ) :
    (a.descFactorial b : ℚ) = ∏ i ∈ Finset.range b, ((a : ℚ) - i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
    by_cases hb : b ≤ a
    · rw [Nat.cast_sub hb]
    · have h0 : a.descFactorial b = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [Nat.cast_eq_zero.mpr h0] at ih
      rw [← ih, zero_mul, zero_mul]

/-- **A Lagrange summand as a multiple of the hypergeometric term.** For $\alpha \le k$,
$r \le \alpha$, $1 \le t \le k + 1$ and $2t + k \ge \alpha + m - r$:
$c_{k+1-\alpha,m,r}(t) = \binom{k+1}{t}\binom{2t+k}{t-1}\,F/D$ with
$D = (k+1)_\alpha(2t+k)_{\alpha+m-r}$.

Source: derived here. -/
theorem termCoeff_eq {k α m r t : ℕ} (hα : α ≤ k) (hr : r ≤ α) (ht1 : 1 ≤ t)
    (htk : t ≤ k + 1) (hD : α + m - r ≤ 2 * t + k) :
    termCoeff (k + 1 - α) m r t =
      ((k + 1).choose t : ℚ) * ((2 * t + k).choose (t - 1) : ℚ) *
        (((k + 1 - t).descFactorial α : ℚ) *
          ((m : ℚ) * ((t - 1).descFactorial (m - 1) : ℚ) *
              ((t + k + 1).descFactorial (α + 1 - r) : ℚ) +
            (r : ℚ) * ((t - 1).descFactorial m : ℚ) * ((t + k + 1).descFactorial (α - r) : ℚ))) /
        (((k + 1).descFactorial α : ℚ) * ((2 * t + k).descFactorial (α + m - r) : ℚ)) := by
  have h1 : ((k + 1).descFactorial α : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
  have h2 : ((2 * t + k).descFactorial (α + m - r) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hD).ne'
  rw [eq_div_iff (mul_ne_zero h1 h2), ← mul_assoc, termCoeff_mul_eq hα hr ht1 htk]
  ring

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
