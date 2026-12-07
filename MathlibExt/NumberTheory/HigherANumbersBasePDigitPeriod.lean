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
# Periods, delays and fractional parts in base `p`

For a prime `p`, a positive rational `x`, an integer `D` and a positive natural number `L`,
the digits at `-(k + L)` and `-k` agree for every integer `k ≥ D + 1` exactly when the
multiplicative order of `p` modulo the prime-to-`p` part of the denominator of `x` divides `L`
and `D ≥ -vₚ(x)`. Indexing over the integers allows the delay to be negative. The paper fixes
an odd prime, but the same floor argument works for `p = 2`.

For a prime `p` and a positive rational `x`, the fractional parts of `x * p ^ n` have
period `Lₓ` for integers `n ≥ Dₓ`. Their average over one period is the average of the
repeating digits divided by `p - 1`. Both parts also apply to `p = 2`.

## References

* Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
  *Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026),
  Article A78, pp. 1–28, Notation 2, Definitions 5–6, Lemma 2, and Lemma 6 (p. 17).
* Lemma 2 cites G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*,
  6th ed., Oxford University Press, 2008, Theorem 136.
-/

namespace MetaMathlibExt

open Finset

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

@[expose] public section

/-- **Average repeating digit.** For a natural number $p$ and a rational number $x$, let $D_x$ be
the delay and $L_x$ the period of the base-$p$ expansion of $x$, and let $[p^k](x)$ be its
$k$-th base-$p$ digit. The average repeating digit of $x$ is
$$\bar{x} = \frac{1}{L_x} \sum_{k=D_x+1}^{D_x+L_x} [p^{-k}](x),$$
with $\bar{x} = 0$ when $L_x = 0$.

Source: Booher, Hsieh, Rivera, Tran, Upton, and Wu, *Higher a-Numbers in `ℤ_p`-Towers via
Counting Lattice Points*, INTEGERS 26 (2026), Article A78, Definition of `x̄`. -/
noncomputable def basePDigitAverage (p : ℕ) (x : ℚ) : ℚ :=
  (∑ k ∈ Icc (basePDelay p x + 1) (basePDelay p x + basePPeriod p x), (basePDigit p x (-k) : ℚ)) /
    basePPeriod p x

end

/-- **The average digit indexed by the preceding exponent.** For a natural number $p$ and a
rational number $x$ of delay $D_x$ and period $L_x$, the average repeating digit is the sum of
the digits at exponents $-(n+1)$ for $D_x\le n<D_x+L_x$, divided by $L_x$. -/
public lemma basePDigitAverage_eq_sum_Ico (p : ℕ) (x : ℚ) :
    basePDigitAverage p x =
      (∑ n ∈ Ico (basePDelay p x) (basePDelay p x + basePPeriod p x),
        (basePDigit p x (-(n + 1)) : ℚ)) / basePPeriod p x := by
  rw [basePDigitAverage]
  congr 1
  rw [sum_Ico_add' (fun k : ℤ ↦ (basePDigit p x (-k) : ℚ)),
    Int.Icc_eq_finset_map, Int.Ico_eq_finset_map]

/-- **Periodicity and average of the fractional parts of $x p^n$.** Let $p$ be a prime and $x$ a
positive rational. Write $\lbrace t \rbrace$ for the fractional part of $t$, $D_x = -v_p(x)$ for
the delay and $L_x$ for the period of the base-$p$ expansion of $x$ (the order of $p$ modulo the
prime-to-$p$ part of the denominator of $x$), and $\bar x$ for the average of its repeating
base-$p$ digits. Then $\lbrace x p^{n + L_x} \rbrace = \lbrace x p^n \rbrace$ for every integer
$n \ge D_x$, and
$$\frac{1}{L_x} \sum_{n = D_x}^{D_x + L_x - 1} \lbrace x p^n \rbrace = \frac{\bar x}{p - 1}.$$

Here $n$ ranges over the integers, since $D_x$ can be negative.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Lemma 6 (`integers-2026-A78-lem-6`). -/
public theorem fract_mul_pow_periodic (p : ℕ) [Fact p.Prime] {x : ℚ} (hx : 0 < x) :
    (∀ n : ℤ, basePDelay p x ≤ n →
        Int.fract (x * (p : ℚ) ^ (n + basePPeriod p x)) = Int.fract (x * (p : ℚ) ^ n)) ∧
      (∑ n ∈ Ico (basePDelay p x) (basePDelay p x + basePPeriod p x), Int.fract (x * (p : ℚ) ^ n)) /
          basePPeriod p x = basePDigitAverage p x / ((p : ℚ) - 1) := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  let D := basePDelay p x
  let L := basePPeriod p x
  let q (n : ℤ) := x * (p : ℚ) ^ n
  let f (n : ℤ) := Int.fract (q n)
  have hper (n : ℤ) (hn : D ≤ n) : f (n + L) = f n := by
    by_cases hL : L = 0
    · simp [hL]
    let a := x * (p : ℚ) ^ n * ((p : ℚ) ^ L - 1)
    have hden : a.den = 1 :=
      (den_mul_zpow_mul_pow_sub_one_eq_one_iff p hx n (Nat.pos_of_ne_zero hL)).mpr
        ⟨dvd_refl L, hn⟩
    apply Int.fract_eq_fract.mpr
    refine ⟨a.num, ?_⟩
    calc
      q (n + L) - q n = a := by
        simp only [q, a, zpow_add₀ hpQ, zpow_natCast]
        ring
      _ = _ := (Rat.intCast_num_of_den_eq_one hden).symm
  refine ⟨hper, ?_⟩
  have hdigit (n : ℤ) : (basePDigit p x (-(n + 1)) : ℚ) = (p : ℚ) * f n - f (n + 1) := by
    rw [basePDigit_neg_eq_floor_emod]
    change (↑(⌊q (n + 1)⌋ % (p : ℤ)) : ℚ) = _
    have hq : q (n + 1) = q n * (p : ℚ) := by
      simp only [q, zpow_add₀ hpQ, zpow_one, mul_assoc]
    have hfloor : ⌊q (n + 1)⌋ / (p : ℤ) = ⌊q n⌋ := by
      rw [hq, Int.mul_natCast_floor_div_cancel hp.ne_zero]
    have h := Int.mul_ediv_add_emod ⌊q (n + 1)⌋ (p : ℤ)
    rw [hfloor] at h
    have hemod : ⌊q (n + 1)⌋ % (p : ℤ) = ⌊q (n + 1)⌋ - (p : ℤ) * ⌊q n⌋ := by
      omega
    rw [hemod, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    simp only [f, Int.fract, hq]
    ring
  have htel : (∑ n ∈ Ico D (D + L), (f (n + 1) - f n)) = f (D + L) - f D := by
    simpa [Int.Ico_eq_finset_map, sum_map, ← add_assoc] using
      (sum_range_sub (fun k : ℕ ↦ f (D + (k : ℤ))) L)
  have hshift : (∑ n ∈ Ico D (D + L), f (n + 1)) = ∑ n ∈ Ico D (D + L), f n := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, htel, hper D le_rfl, sub_self]
  have havg : (∑ n ∈ Ico D (D + L), (basePDigit p x (-(n + 1)) : ℚ)) =
      ((p : ℚ) - 1) * ∑ n ∈ Ico D (D + L), f n := by
    simp_rw [hdigit]
    rw [sum_sub_distrib, ← mul_sum, hshift, sub_one_mul]
  rw [basePDigitAverage_eq_sum_Ico, havg, mul_div_assoc, mul_comm ((p : ℚ) - 1),
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hp1.ne')]

end MetaMathlibExt
