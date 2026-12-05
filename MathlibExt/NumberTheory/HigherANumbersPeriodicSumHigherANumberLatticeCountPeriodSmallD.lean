/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HigherANumbersLatticeCountSums
public import MathlibExt.NumberTheory.HigherANumbersPeriodicSumFloorMulPowModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.HigherANumbersBasePDigitPeriod


/-!
# Periods of higher `a`-numbers for small `d`

For prime `p`, `d ∣ p - 1`, `d = 1 ∨ d = 2`, and `r > 0`, the lattice-point count
minus its quadratic term is periodic from the base-`p` delay of `γ⁻¹`. Its base-`p`
period divides twice any eventual period. Integral boundaries reduce the count to
quadratic fractional-part terms; equal or complementary fractions give the converse.

Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 6.
-/

open Finset

namespace MetaMathlibExt

private lemma small_d_parameters (p d r : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (hd12 : d = 1 ∨ d = 2) :
    ∃ t g : ℕ, 0 < t ∧ 0 < g ∧ towerTau p d = t ∧ towerGamma p d r = g := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rcases hd12 with rfl | rfl
  · refine ⟨p + 1, (p - 1) * r + (p + 1), by omega, by omega, ?_, ?_⟩
    · simp [towerTau]
    · simp [towerGamma, Nat.cast_sub hp]
  · obtain ⟨k, hk⟩ := hd
    have hpk : p = 2 * k + 1 := by omega
    refine ⟨k + 1, k * r + (k + 1), by omega, by omega, ?_, ?_⟩ <;>
      rw [hpk] <;> simp only [towerTau, towerGamma, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one] <;> ring

private lemma delta_eq_zero_of_integral_tau (p d t : ℕ) [Fact p.Prime]
    (ht : towerTau p d = t) (htpos : 0 < t) {i : ℕ} (hi : 0 < i) :
    higherANumberDelta p d i = 0 := by
  have hmul : towerTau p d * i = ((t * i : ℕ) : ℚ) := by rw [ht, Nat.cast_mul]
  have hmu : towerMu p d i = ⌊towerTau p d * i⌋ := by
    unfold towerMu
    rw [hmul]
    split_ifs <;> simp only [Int.floor_natCast, Int.ceil_natCast]
  have h := towerMu_eq_floor_add_delta p d (i := i) (by rw [hmul]; positivity)
  rw [hmu] at h
  omega

private lemma triangle_sum (a M : ℕ) (ha : 0 < a) :
    (∑ i ∈ Icc 1 ⌊(M : ℚ) / a⌋₊, ((M : ℚ) - ⌊(a : ℚ) * i⌋)) =
      ((M : ℚ) ^ 2 / a - M) / 2 +
        (a : ℚ) / 2 * Int.fract ((M : ℚ) / a) * (1 - Int.fract ((M : ℚ) / a)) := by
  have hsum (m : ℕ) : (∑ i ∈ Icc 1 m, ((M : ℚ) - (a : ℚ) * i)) =
      (M : ℚ) * m - (a : ℚ) * m * (m + 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos m), ih]
      push_cast
      ring
  have hfloor : (⌊(M : ℚ) / a⌋₊ : ℚ) = (M : ℚ) / a - Int.fract ((M : ℚ) / a) := by
    rw [natCast_floor_eq_intCast_floor (by positivity), Int.fract]
    ring
  simp_rw [← Nat.cast_mul, Int.floor_natCast, Int.cast_natCast, Nat.cast_mul]
  rw [hsum, hfloor]
  field_simp
  ring

private lemma residual_formula (p d r n t g : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (ht : towerTau p d = t) (hg : towerGamma p d r = g)
    (htpos : 0 < t) (hgpos : 0 < g) :
    higherANumberLatticeCount p d r n -
        1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n) =
      (t : ℚ) / 2 * Int.fract ((p : ℚ) ^ n / t) * (1 - Int.fract ((p : ℚ) ^ n / t)) -
        (g : ℚ) / 2 * Int.fract ((p : ℚ) ^ n / g) * (1 - Int.fract ((p : ℚ) ^ n / g)) := by
  have hdelta (m : ℕ) : (∑ i ∈ Icc 1 m, (higherANumberDelta p d i : ℚ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [delta_eq_zero_of_integral_tau p d t ht htpos (mem_Icc.mp hi).1, Nat.cast_zero]
  rw [(higherANumberLatticeCount_eq_sums p d hd r n).2, hdelta, hdelta, ht, hg]
  simp only [sub_zero, sub_self, ← Nat.cast_pow]
  rw [triangle_sum t (p ^ n) htpos, triangle_sum g (p ^ n) hgpos]
  push_cast
  rw [pow_mul]
  field_simp
  ring

private lemma fract_quadratic_neg (x : ℚ) :
    Int.fract (-x) * (1 - Int.fract (-x)) = Int.fract x * (1 - Int.fract x) := by
  by_cases hx : Int.fract x = 0
  · rw [(Int.fract_neg_eq_zero).2 hx, hx]
  · rw [Int.fract_neg hx]
    ring

private lemma tau_quadratic_constant (p d : ℕ) (hd : d ≠ 0)
    (n : ℕ) :
    Int.fract ((p : ℚ) ^ n / towerTau p d) *
        (1 - Int.fract ((p : ℚ) ^ n / towerTau p d)) =
      Int.fract (1 / towerTau p d) * (1 - Int.fract (1 / towerTau p d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (p : ℚ) ^ (n + 1) / towerTau p d =
        ((p ^ n * d : ℕ) : ℚ) + -((p : ℚ) ^ n / towerTau p d) := by
      rw [towerTau]
      push_cast
      field_simp [hd]
      ring
    rw [hstep, Int.fract_natCast_add, fract_quadratic_neg, ih]

private lemma quadratic_fraction_implies_period (p : ℕ) [Fact p.Prime] (x : ℚ)
    (hx : 0 < x) (n L : ℕ) (hL : 0 < L)
    (h : Int.fract (x * (p : ℚ) ^ (n + L)) *
        (1 - Int.fract (x * (p : ℚ) ^ (n + L))) =
      Int.fract (x * (p : ℚ) ^ n) * (1 - Int.fract (x * (p : ℚ) ^ n))) :
    basePPeriod p x ∣ 2 * L := by
  let a : ℚ := x * (p : ℚ) ^ n
  let b : ℚ := x * (p : ℚ) ^ (n + L)
  have hb : b = a * (p : ℚ) ^ L := by simp [a, b, pow_add, mul_assoc]
  have hfactor : (Int.fract b - Int.fract a) *
      (Int.fract b + Int.fract a - 1) = 0 := by
    change Int.fract b * (1 - Int.fract b) = Int.fract a * (1 - Int.fract a) at h
    nlinarith [h]
  have hint : (x * (p : ℚ) ^ (n : ℤ) * ((p : ℚ) ^ (2 * L) - 1)).den = 1 := by
    rcases mul_eq_zero.mp hfactor with hsame | hcomp
    · have heq : a * ((p : ℚ) ^ L - 1) = ((⌊b⌋ - ⌊a⌋ : ℤ) : ℚ) := by
        rw [Int.fract, Int.fract] at hsame
        push_cast
        nlinarith [hb]
      have heq2 : x * (p : ℚ) ^ (n : ℤ) * ((p : ℚ) ^ (2 * L) - 1) =
          (((⌊b⌋ - ⌊a⌋) * ((p : ℤ) ^ L + 1) : ℤ) : ℚ) := by
        push_cast at heq ⊢
        rw [← heq, zpow_natCast, show 2 * L = L * 2 by omega, pow_mul]
        dsimp [a]
        ring
      rw [heq2, Rat.den_intCast]
    · have heq : a * ((p : ℚ) ^ L + 1) = ((⌊b⌋ + ⌊a⌋ + 1 : ℤ) : ℚ) := by
        rw [Int.fract, Int.fract] at hcomp
        push_cast
        nlinarith [hb]
      have heq2 : x * (p : ℚ) ^ (n : ℤ) * ((p : ℚ) ^ (2 * L) - 1) =
          (((⌊b⌋ + ⌊a⌋ + 1) * ((p : ℤ) ^ L - 1) : ℤ) : ℚ) := by
        push_cast at heq ⊢
        rw [← heq, zpow_natCast, show 2 * L = L * 2 by omega, pow_mul]
        dsimp [a]
        ring
      rw [heq2, Rat.den_intCast]
  exact ((den_mul_zpow_mul_pow_sub_one_eq_one_iff p hx (n : ℤ) (by omega)).1 hint).1

/-- **Period of higher $a$-numbers for $d = 1$ or $d = 2$.** Let $p$ be a prime, let $d$ be $1$
or $2$ with $d \mid p - 1$, let $r \ge 1$, let $\tau = (p + 1)/d$ and
$\gamma = ((p - 1) r + (p + 1))/d$, and for each natural number $n$ let $A_r(n)$ be the
lattice-point count for the $r$-th higher $a$-number at level $n$ and
$R(n) = A_r(n) - \frac{1}{2} (\tau^{-1} - \gamma^{-1}) p^{2n}$. Let $L$ be the period and $D$ the
delay of the base-$p$ expansion of $\gamma^{-1}$. Then $R(n + L) = R(n)$ for every natural number
$n \ge D$, and $L \mid 2L'$ for all natural numbers $L' > 0$ and $N$ such that
$R(n + L') = R(n)$ for every $n \ge N$.

In particular $R$ has no linear term in $n$, and its minimal eventual period is $L$ when $L$ is
odd and $L$ or $L/2$ when $L$ is even.

Source: Jeremy Booher, Jack Hsieh, Rakesh Rivera, Vincent Tran, James Upton, and Carol Wu,
*Higher a-Numbers in `ℤ_p`-Towers via Counting Lattice Points*, INTEGERS 26 (2026), Article A78,
Corollary 6 (`integers-2026-A78-cor-6`). -/
public theorem higherANumberLatticeCount_period_small_d (p d : ℕ) [Fact p.Prime]
    (hd : d ∣ p - 1) (hd12 : d = 1 ∨ d = 2) (r : ℕ) (hr : 0 < r) :
    (∀ n : ℕ, basePDelay p (towerGamma p d r)⁻¹ ≤ n →
        higherANumberLatticeCount p d r (n + basePPeriod p (towerGamma p d r)⁻¹) -
            1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) *
              (p : ℚ) ^ (2 * (n + basePPeriod p (towerGamma p d r)⁻¹)) =
          higherANumberLatticeCount p d r n -
            1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n)) ∧
      ∀ L' N : ℕ, 0 < L' → (∀ n ≥ N,
          higherANumberLatticeCount p d r (n + L') -
              1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * (n + L')) =
            higherANumberLatticeCount p d r n -
              1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n)) →
        basePPeriod p (towerGamma p d r)⁻¹ ∣ 2 * L'
    := by
  obtain ⟨t, g, htpos, hgpos, ht, hg⟩ := small_d_parameters p d r hd hd12
  have hd0 : d ≠ 0 := by rcases hd12 with h | h <;> omega
  have hgQ : (0 : ℚ) < towerGamma p d r := by
    have hpQ : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hrQ : (0 : ℚ) < r := Nat.cast_pos.mpr hr
    have hdQ : (0 : ℚ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    rw [towerGamma]
    positivity
  have htconst (n : ℕ) :
      (t : ℚ) / 2 * Int.fract ((p : ℚ) ^ n / t) * (1 - Int.fract ((p : ℚ) ^ n / t)) =
        (t : ℚ) / 2 * Int.fract (1 / (t : ℚ)) * (1 - Int.fract (1 / (t : ℚ))) := by
    have h := tau_quadratic_constant p d hd0 n
    rw [ht] at h
    simpa only [mul_assoc] using congrArg (fun z : ℚ => (t : ℚ) / 2 * z) h
  have hform (n : ℕ) : higherANumberLatticeCount p d r n -
      1 / 2 * ((towerTau p d)⁻¹ - (towerGamma p d r)⁻¹) * (p : ℚ) ^ (2 * n) =
        (t : ℚ) / 2 * Int.fract (1 / (t : ℚ)) * (1 - Int.fract (1 / (t : ℚ))) -
          (g : ℚ) / 2 * Int.fract ((p : ℚ) ^ n / g) *
            (1 - Int.fract ((p : ℚ) ^ n / g)) := by
    rw [residual_formula p d r n t g hd ht hg htpos hgpos, htconst]
  constructor
  · intro n hn
    rw [hform, hform]
    have hfract := (fract_mul_pow_periodic p (inv_pos.mpr hgQ)).1 (n : ℤ) hn
    have hfract' : Int.fract ((p : ℚ) ^
        (n + basePPeriod p (towerGamma p d r)⁻¹) / g) =
        Int.fract ((p : ℚ) ^ n / g) := by
      simpa only [← Int.natCast_add, zpow_natCast, inv_mul_eq_div, hg] using hfract
    rw [hfract']
  · intro L' N hL hperiod
    have h := hperiod N le_rfl
    rw [hform, hform] at h
    apply quadratic_fraction_implies_period p (towerGamma p d r)⁻¹ (inv_pos.mpr hgQ) N L' hL
    simp only [inv_mul_eq_div, hg]
    have hscaled : (g : ℚ) / 2 *
        (Int.fract ((p : ℚ) ^ (N + L') / g) * (1 - Int.fract ((p : ℚ) ^ (N + L') / g))) =
        (g : ℚ) / 2 *
          (Int.fract ((p : ℚ) ^ N / g) * (1 - Int.fract ((p : ℚ) ^ N / g))) := by
      linarith only [h]
    exact mul_left_cancel₀ (by positivity : (g : ℚ) / 2 ≠ 0) hscaled

end MetaMathlibExt
