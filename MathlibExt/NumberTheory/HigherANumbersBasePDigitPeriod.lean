/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumFloorMulPowModEq
public import MathlibExt.NumberTheory.HigherANumbersTowerTauAdjacentDigits

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Period and delay of base-`p` digits of a rational number

For a prime `p`, a positive rational `x`, an integer `D` and a positive natural number `L`,
the digits at `-(k + L)` and `-k` agree for every integer `k ≥ D + 1` exactly when the
multiplicative order of `p` modulo the prime-to-`p` part of the denominator of `x` divides `L`
and `D ≥ -vₚ(x)`. Indexing over the integers allows the delay to be negative. The paper fixes
an odd prime, but the same floor argument works for `p = 2`.

## References

* Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026),
  Article A78, pp. 1–28, Notation 2, Definitions 5–6, and Lemma 2.
* Lemma 2 cites G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*,
  6th ed., Oxford University Press, 2008, Theorem 136.
-/

namespace MetaMathlibExt

private theorem digit_period_iff_den_eq_one (p : ℕ) (hp : 1 < p) (x : ℚ) (D : ℤ) (L : ℕ) :
    (∀ k : ℤ, D + 1 ≤ k → basePDigit p x (-(k + L)) = basePDigit p x (-k)) ↔
      (x * (p : ℚ) ^ D * ((p : ℚ) ^ L - 1)).den = 1 := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := zero_lt_one.trans hp1
  have hpn : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let q (j : ℤ) : ℚ := x * (p : ℚ) ^ j
  let a : ℚ := x * (p : ℚ) ^ D * ((p : ℚ) ^ L - 1)
  have hscale (n : ℕ) : q (D + n + L) - q (D + n) = a * (p : ℚ) ^ n := by
    simp only [q, a, zpow_add₀ hp0.ne', zpow_natCast]
    ring
  constructor
  · intro h
    let F (j : ℤ) : ℤ := ⌊q (j + L)⌋ - ⌊q j⌋
    have hfloor (j : ℤ) : ⌊q (j + 1)⌋ / (p : ℤ) = ⌊q j⌋ := by
      have hq : q (j + 1) = q j * (p : ℚ) := by
        simp only [q, zpow_add₀ hp0.ne', zpow_one, mul_assoc]
      rw [hq, Int.mul_natCast_floor_div_cancel hpn]
    have hstep (j : ℤ) (hj : D ≤ j) : F (j + 1) = (p : ℤ) * F j := by
      have hd := (basePDigit_neg_eq_iff p x x (j + 1 + L) (j + 1)).mp (h (j + 1) (by omega))
      change ⌊q (j + 1 + L)⌋ % (p : ℤ) = ⌊q (j + 1)⌋ % (p : ℤ) at hd
      rw [add_right_comm j 1 (L : ℤ)] at hd
      have h₁ := Int.mul_ediv_add_emod ⌊q (j + L + 1)⌋ (p : ℤ)
      have h₂ := Int.mul_ediv_add_emod ⌊q (j + 1)⌋ (p : ℤ)
      rw [hfloor] at h₁ h₂
      change ⌊q (j + 1 + L)⌋ - ⌊q (j + 1)⌋ = (p : ℤ) * (⌊q (j + L)⌋ - ⌊q j⌋)
      rw [add_right_comm j 1 (L : ℤ), ← h₁, ← h₂, hd]
      ring
    have hF (n : ℕ) : F (D + n) = F D * (p : ℤ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Int.natCast_succ, ← add_assoc, hstep _ (by omega), ih, pow_succ]
        ring
    -- A nonzero error would grow under multiplication by successive powers of p.
    have ha : a - (F D : ℚ) = 0 := by
      by_contra hne
      have hpos : 0 < |a - (F D : ℚ)| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |a - (F D : ℚ)|) hp1
      have hb : |(q (D + n + L) - q (D + n)) - (F (D + n) : ℚ)| < 1 := by
        rw [abs_lt]
        dsimp only [F]
        push_cast
        constructor <;> linarith only [Int.floor_le (q (D + n + L)),
          Int.lt_floor_add_one (q (D + n + L)), Int.floor_le (q (D + n)),
          Int.lt_floor_add_one (q (D + n))]
      rw [hscale, hF, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        ← sub_mul, abs_mul, abs_of_pos (pow_pos hp0 n)] at hb
      exact ((div_lt_iff₀ hpos).mp hn).not_gt (by rwa [mul_comm])
    change a.den = 1
    rw [sub_eq_zero.mp ha, Rat.den_intCast]
  · intro h k hk
    change a.den = 1 at h
    have ha : (a.num : ℚ) = a := Rat.intCast_num_of_den_eq_one h
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = D + (n + 1 : ℕ) := ⟨(k - D - 1).toNat, by omega⟩
    have hq : q (D + (n + 1 : ℕ) + L) =
        q (D + (n + 1 : ℕ)) + (((a.num * (p : ℤ) ^ n) * p : ℤ) : ℚ) := by
      have hs := hscale (n + 1)
      rw [← ha, pow_succ] at hs
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_assoc, add_comm] using
        sub_eq_iff_eq_add.mp hs
    apply (basePDigit_neg_eq_iff p x x _ _).mpr
    change ⌊q (D + (n + 1 : ℕ) + L)⌋ ≡ ⌊q (D + (n + 1 : ℕ))⌋ [ZMOD p]
    rw [hq, Int.floor_add_intCast]
    exact Int.add_mul_emod_self_right _ _ _

/-- **Minimal period and delay of base-$p$ digits.** Let $p$ be a prime and $x > 0$ a rational
number, write $[p^j](x)$ for the $j$-th base-$p$ digit of $x$, and let $L_x$ be the period and
$D_x = -v_p(x)$ the delay of the base-$p$ expansion of $x$. For every integer $D$ and every
natural number $L > 0$, the identity $[p^{-(k+L)}](x) = [p^{-k}](x)$ holds for all integers
$k \ge D + 1$ if and only if $L_x$ divides $L$ and $D_x \le D$. Thus $L_x$ is the minimal period
and $D_x$ the minimal delay of the digit sequence $k \mapsto [p^{-k}](x)$.

For $v_p(x) > 0$ the delay $D_x$ is negative.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Lemma 2 (`integers-2026-A78-lem-2`). -/
public theorem basePDigit_eventually_periodic_iff (p : ℕ) [Fact p.Prime] {x : ℚ}
    (hx : 0 < x) (D : ℤ) {L : ℕ} (hL : 0 < L) :
    (∀ k : ℤ, D + 1 ≤ k → basePDigit p x (-(k + L)) = basePDigit p x (-k)) ↔
      basePPeriod p x ∣ L ∧ basePDelay p x ≤ D :=
  (digit_period_iff_den_eq_one p (Fact.out : p.Prime).one_lt x D L).trans
    (den_mul_zpow_mul_pow_sub_one_eq_one_iff p hx D hL)

end MetaMathlibExt
