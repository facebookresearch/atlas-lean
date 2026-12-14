/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import MathlibExt.NumberTheory.PowAddPowEqSq
import MathlibExt.NumberTheory.PrimePairExponentialDiophantineTwoMulSqAddOneEqThreePowIff
import MathlibExt.NumberTheory.PrimePowAddOneEqSq
import MathlibExt.NumberTheory.SmallPrimePowerSquares
import MathlibExt.NumberTheory.ThreePowEqSqAddTwoIff

/-!
# The exponential equations `±2ˣ ± (2ᵏ · 3)ʸ = z²`

Theorem 10 of Zhang and Li: the solutions of the six equations
`(-1)^α 2^x + (-1)^β (2^k · 3)^y = z^2` with `α, β, k ∈ {0, 1}` and `αβ = 0`, read in the
integers. Each equation is first rewritten in the natural numbers.

* `2^x + 3^y = z^2` is `Nat.two_pow_add_three_pow_eq_sq_iff`.
* `2^x = 3^y + z^2` and `3^y = 2^x + z^2`: reduction mod `3` or mod `4` makes the exponent of
  the square side even, and the difference of squares splits into two powers of one prime. The
  remaining equations `3^y + 1 = 2^m` and `3^b = 2^m + 1` are solved mod `8`.
* `2^x + 6^y = z^2`, `2^x = 6^y + z^2` and `6^y = 2^x + z^2`: comparing `x` with `y`, the
  power of two in `z^2` is even and its odd part is a square (`two_pow_mul_odd_eq_sq`), which
  reduces each case to one of the previous equations, to `2v^2 + 1 = 3^y`
  (`two_mul_sq_add_one_eq_three_pow_iff`), or to a size or congruence contradiction.

## References

* Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for Prime
  Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Theorem 10.
-/

namespace MetaMathlibExt

private lemma three_pow_mod_eight (y : ℕ) : 3 ^ y % 8 = if y % 2 = 0 then 1 else 3 := by
  induction y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

private lemma sq_mod_three (w : ℕ) : w ^ 2 % 3 = 0 ∨ w ^ 2 % 3 = 1 := by
  have h := Nat.mod_lt w (show 0 < 3 by norm_num)
  have : w ^ 2 % 3 = (w % 3) ^ 2 % 3 := Nat.pow_mod w 2 3
  interval_cases hw : w % 3 <;> simp_all

private lemma sq_mod_four (w : ℕ) : w ^ 2 % 4 = 0 ∨ w ^ 2 % 4 = 1 := by
  have h := Nat.mod_lt w (show 0 < 4 by norm_num)
  have : w ^ 2 % 4 = (w % 4) ^ 2 % 4 := Nat.pow_mod w 2 4
  interval_cases hw : w % 4 <;> simp_all

/-- A square that is a power of two times an odd number: the exponent is even and the odd
factor is a square. -/
private lemma two_pow_mul_odd_eq_sq : ∀ (a : ℕ) {k z : ℕ}, Odd k → 2 ^ a * k = z ^ 2 →
    Even a ∧ ∃ w, k = w ^ 2 ∧ z = 2 ^ (a / 2) * w := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro k z hk h
    rcases a with _ | _ | n
    · exact ⟨⟨0, rfl⟩, z, by simpa using h, by simp⟩
    · exfalso
      have h2 : 2 ∣ z ^ 2 := ⟨k, by rw [← h]; ring⟩
      obtain ⟨t, rfl⟩ := (Nat.prime_two.dvd_of_dvd_pow h2)
      obtain ⟨j, rfl⟩ := hk
      have : 2 * (2 * j + 1) = 4 * t ^ 2 := by
        calc 2 * (2 * j + 1) = 2 ^ (0 + 1) * (2 * j + 1) := by ring
          _ = (2 * t) ^ 2 := h
          _ = 4 * t ^ 2 := by ring
      omega
    · have h2 : 2 ∣ z ^ 2 := ⟨2 ^ (n + 1) * k, by rw [← h]; ring⟩
      obtain ⟨t, rfl⟩ := (Nat.prime_two.dvd_of_dvd_pow h2)
      have h' : 2 ^ n * k = t ^ 2 := by
        have : 4 * (2 ^ n * k) = 4 * t ^ 2 := by
          calc 4 * (2 ^ n * k) = 2 ^ (n + 1 + 1) * k := by ring
            _ = (2 * t) ^ 2 := h
            _ = 4 * t ^ 2 := by ring
        omega
      obtain ⟨he, w, hw, ht⟩ := ih n (by omega) hk h'
      refine ⟨by rcases he with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩, w, hw, ?_⟩
      rw [ht, show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]
      ring

private lemma two_pow_mod_three (x : ℕ) : 2 ^ x % 3 = if x % 2 = 0 then 1 else 2 := by
  induction x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

private lemma pow_eq_pow_iff_three {a b : ℕ} (h : 3 ^ a = 3 ^ b) : a = b :=
  Nat.pow_right_injective (by norm_num) h

private lemma pow_eq_pow_iff_two {a b : ℕ} (h : 2 ^ a = 2 ^ b) : a = b :=
  Nat.pow_right_injective (le_refl 2) h

/-- `3^y + 1 = 2^m` only for `(y, m) = (0, 1), (1, 2)`. -/
private lemma three_pow_add_one_eq_two_pow {y m : ℕ} (h : 3 ^ y + 1 = 2 ^ m) :
    (y = 0 ∧ m = 1) ∨ (y = 1 ∧ m = 2) := by
  have h8 := three_pow_mod_eight y
  rcases m with _ | _ | _ | m
  · simp at h
  · left
    exact ⟨pow_eq_pow_iff_three (by simpa using h), rfl⟩
  · right
    exact ⟨pow_eq_pow_iff_three (by simp at h; omega), rfl⟩
  · exfalso
    have : 2 ^ (m + 1 + 1 + 1) = 8 * 2 ^ m := by ring
    split_ifs at h8 <;> omega

/-- `3^b = 2^m + 1` only for `(m, b) = (1, 1), (3, 2)`. -/
private lemma three_pow_eq_two_pow_add_one {b m : ℕ} (h : 3 ^ b = 2 ^ m + 1) :
    (m = 1 ∧ b = 1) ∨ (m = 3 ∧ b = 2) := by
  rcases m with _ | _ | m
  · exfalso
    rcases b with _ | b
    · simp at h
    · rw [pow_succ] at h
      omega
  · left
    exact ⟨rfl, pow_eq_pow_iff_three (by simpa using h)⟩
  · right
    have h8 := three_pow_mod_eight b
    have h4 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
    have hb : b % 2 = 0 := by
      by_contra hb
      simp only [hb, ↓reduceIte] at h8
      omega
    obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
    have hsq : 2 ^ (m + 2) + 1 = (3 ^ c) ^ 2 := by rw [← pow_mul, mul_comm, ← h]
    rcases (prime_pow_add_one_eq_sq_iff Nat.prime_two (m + 2) (3 ^ c)).mp hsq with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨-, hm, hc⟩ := h1
      have : c = 1 := pow_eq_pow_iff_three (by simpa using hc)
      omega
    · simp at h1

/-- `2^x = 3^y + z^2` only for `(0, 0, 0)`, `(1, 0, 1)` and `(2, 1, 1)`. -/
private lemma two_pow_eq_three_pow_add_sq {x y z : ℕ} (h : 2 ^ x = 3 ^ y + z ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1) ∨ (x, y, z) = (2, 1, 1) := by
  simp only [Prod.mk.injEq]
  rcases y with _ | y
  · rcases x with _ | _ | x
    · left
      simp only [pow_zero] at h
      have hz : z ^ 2 = 0 := by omega
      exact ⟨rfl, rfl, (pow_eq_zero_iff two_ne_zero).mp hz⟩
    · right; left
      norm_num at h
      have hz : z ≤ 1 := by nlinarith
      interval_cases z <;> simp_all
    · exfalso
      have h4 : 2 ^ (x + 1 + 1) = 4 * 2 ^ x := by ring
      have := sq_mod_four z
      simp at h
      omega
  · right; right
    -- `x` is even, by reduction mod 3
    have h3 := two_pow_mod_three x
    have hs := sq_mod_three z
    have hmod : 2 ^ x % 3 = z ^ 2 % 3 := by
      rw [h, pow_succ]
      omega
    have hx : x % 2 = 0 := by
      by_contra hx
      simp only [hx, ↓reduceIte] at h3
      omega
    obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
    have hA : (2 ^ a) ^ 2 = 3 ^ (y + 1) + z ^ 2 := by rw [← pow_mul, mul_comm, h]
    have hpos : 0 < 3 ^ (y + 1) := by positivity
    have hz : z < 2 ^ a := by
      by_contra hz
      push Not at hz
      have := Nat.pow_le_pow_left hz 2
      omega
    obtain ⟨d, hd⟩ : ∃ d, 2 ^ a = z + d := ⟨2 ^ a - z, by omega⟩
    have hd0 : 0 < d := by omega
    have hfac : d * (2 * z + d) = 3 ^ (y + 1) := by rw [hd] at hA; nlinarith
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro _ hfac)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro_left _ hfac)
    have hi0 : i = 0 := by
      by_contra hi0
      have h3d : 3 ∣ d := by rw [hi]; exact dvd_pow_self 3 hi0
      have hj0 : j ≠ 0 := by
        rintro rfl
        have : 3 ≤ d := Nat.le_of_dvd hd0 h3d
        simp at hj
        omega
      have h3e : 3 ∣ 2 * z + d := by rw [hj]; exact dvd_pow_self 3 hj0
      have h32 : 3 ∣ 2 ^ a := by rw [hd]; omega
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h32)
      omega
    subst hi0
    simp only [pow_zero] at hi
    subst hi
    have key : 3 ^ (y + 1) + 1 = 2 ^ (a + 1) := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    rcases three_pow_add_one_eq_two_pow key with ⟨h1, -⟩ | ⟨h1, h2⟩
    · omega
    · have ha : a = 1 := by omega
      subst ha
      refine ⟨rfl, by omega, by simp at hd; omega⟩

/-- `3^y = 2^x + z^2` only for `(0, 0, 0)`, `(1, 1, 1)`, `(1, 3, 5)`, `(3, 2, 1)` and
`(5, 4, 7)`. -/
private lemma three_pow_eq_two_pow_add_sq {x y z : ℕ} (h : 3 ^ y = 2 ^ x + z ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (1, 3, 5) ∨
      (x, y, z) = (3, 2, 1) ∨ (x, y, z) = (5, 4, 7) := by
  simp only [Prod.mk.injEq]
  rcases x with _ | _ | x
  · rcases y with _ | y
    · left
      simp only [pow_zero] at h
      have hz : z ^ 2 = 0 := by omega
      exact ⟨rfl, rfl, (pow_eq_zero_iff two_ne_zero).mp hz⟩
    · exfalso
      have := sq_mod_three z
      rw [pow_succ] at h
      simp at h
      omega
  · have h' : 3 ^ y = z ^ 2 + 2 := by simp at h; omega
    rcases (three_pow_eq_sq_add_two_iff y z).mp h' with h1 | h1 <;>
      simp only [Prod.mk.injEq] at h1 <;> omega
  · right; right; right
    have h4 : 2 ^ (x + 1 + 1) = 4 * 2 ^ x := by ring
    have h8 := three_pow_mod_eight y
    have hs := sq_mod_four z
    -- `z` is odd and `y` is even
    have hz2 : z ^ 2 % 4 = 1 := by
      rcases hs with hs | hs
      · exfalso
        split_ifs at h8 <;> omega
      · exact hs
    have hzodd : z % 2 = 1 := by
      rcases Nat.even_or_odd z with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso
        subst ht
        have : (t + t) ^ 2 = 4 * t ^ 2 := by ring
        omega
      · omega
    have hy : y % 2 = 0 := by
      by_contra hy
      simp only [hy, ↓reduceIte] at h8
      omega
    obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
    have hB : (3 ^ b) ^ 2 = 2 ^ (x + 2) + z ^ 2 := by rw [← pow_mul, mul_comm, h]
    have hpos : 0 < 2 ^ (x + 2) := by positivity
    have hz : z < 3 ^ b := by
      by_contra hz
      push Not at hz
      have := Nat.pow_le_pow_left hz 2
      omega
    obtain ⟨d, hd⟩ : ∃ d, 3 ^ b = z + d := ⟨3 ^ b - z, by omega⟩
    have hd0 : 0 < d := by omega
    have hfac : d * (2 * z + d) = 2 ^ (x + 2) := by rw [hd] at hB; nlinarith
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hfac)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hfac)
    have h3odd : 3 ^ b % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have hi1 : i = 1 := by
      rcases i with _ | _ | i
      · exfalso
        simp at hi
        omega
      · rfl
      · exfalso
        have h4d : 4 ∣ d := by rw [hi, pow_succ, pow_succ]; exact ⟨2 ^ i, by ring⟩
        rcases j with _ | _ | j
        · simp at hj; omega
        · simp at hj
          have : 4 ≤ d := Nat.le_of_dvd hd0 h4d
          omega
        · have h4e : 4 ∣ 2 * z + d := by rw [hj, pow_succ, pow_succ]; exact ⟨2 ^ j, by ring⟩
          omega
    subst hi1
    simp only [pow_one] at hi
    subst hi
    have key : 3 ^ b = 2 ^ x + 1 := by
      have : 2 ^ (x + 2) = 4 * 2 ^ x := by ring
      omega
    rcases three_pow_eq_two_pow_add_one key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      norm_num at hd
      omega
    · right
      norm_num at hd
      omega

private lemma six_pow_eq (n : ℕ) : 6 ^ n = 2 ^ n * 3 ^ n := by
  rw [← mul_pow]
  norm_num

/-- `2^x = 6^y + z^2` only for `(0, 0, 0)` and `(1, 0, 1)`. -/
private lemma two_pow_eq_six_pow_add_sq {x y z : ℕ} (h : 2 ^ x = 6 ^ y + z ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1) := by
  rcases y with _ | y
  · rcases two_pow_eq_three_pow_add_sq (x := x) (y := 0) (z := z) (by simpa using h) with
      h1 | h1 | h1
    · left; exact h1
    · right; exact h1
    · simp at h1
  · exfalso
    rw [six_pow_eq] at h
    have h3 : 1 < 3 ^ (y + 1) := Nat.one_lt_pow (by omega) (by norm_num)
    have h2pos : 0 < 2 ^ (y + 1) := by positivity
    have hlt : y + 1 < x := by
      by_contra hx
      push Not at hx
      have : 2 ^ x ≤ 2 ^ (y + 1) := Nat.pow_le_pow_right (by norm_num) hx
      nlinarith
    obtain ⟨e, rfl⟩ : ∃ e, x = y + 1 + (e + 1) := ⟨x - (y + 1) - 1, by omega⟩
    rw [pow_add 2 (y + 1) (e + 1)] at h
    have hge : 3 ^ (y + 1) ≤ 2 ^ (e + 1) := by
      by_contra hc
      push Not at hc
      have := Nat.mul_lt_mul_of_pos_left hc h2pos
      omega
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ (e + 1) = 3 ^ (y + 1) + k := ⟨_, (Nat.add_sub_of_le hge).symm⟩
    have hkz : 2 ^ (y + 1) * k = z ^ 2 := by
      rw [hk, mul_add] at h
      omega
    have hkodd : Odd k := by
      have h2e : 2 ^ (e + 1) % 2 = 0 := by rw [pow_succ]; omega
      have h3o : 3 ^ (y + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨hev, w, rfl, -⟩ := two_pow_mul_odd_eq_sq (y + 1) hkodd hkz
    rcases two_pow_eq_three_pow_add_sq hk with h1 | h1 | h1 <;>
      simp only [Prod.mk.injEq] at h1
    · omega
    · omega
    · obtain ⟨-, hy, -⟩ := h1
      rw [hy] at hev
      exact absurd hev (by decide)

/-- `6^y = 2^x + z^2` only for `(0, 0, 0)`, `(1, 1, 2)`, `(5, 2, 2)`, `(9, 4, 28)` and
`(5, 5, 88)`. -/
private lemma six_pow_eq_two_pow_add_sq {x y z : ℕ} (h : 6 ^ y = 2 ^ x + z ^ 2) :
    (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 2) ∨ (x, y, z) = (5, 2, 2) ∨
      (x, y, z) = (9, 4, 28) ∨ (x, y, z) = (5, 5, 88) := by
  simp only [Prod.mk.injEq]
  rcases y with _ | y
  · left
    have h2 : 0 < 2 ^ x := by positivity
    simp only [pow_zero] at h
    have hz : z ^ 2 = 0 := by omega
    have hx : 2 ^ x = 2 ^ 0 := by rw [pow_zero]; omega
    exact ⟨pow_eq_pow_iff_two hx, rfl, (pow_eq_zero_iff two_ne_zero).mp hz⟩
  rw [six_pow_eq] at h
  have h2pos : 0 < 2 ^ (y + 1) := by positivity
  have h3o : 3 ^ (y + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  rcases lt_trichotomy x (y + 1) with hlt | heq | hgt
  · exfalso
    obtain ⟨E, hE⟩ : ∃ E, y + 1 = x + (E + 1) := ⟨y - x, by omega⟩
    have hP : 0 < 2 ^ (E + 1) * 3 ^ (y + 1) := by positivity
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ (E + 1) * 3 ^ (y + 1) = k + 1 := ⟨_, (Nat.sub_add_cancel hP).symm⟩
    have h2 : 2 ^ (y + 1) = 2 ^ x * 2 ^ (E + 1) := by rw [hE, pow_add]
    have hkz : 2 ^ x * k = z ^ 2 := by
      rw [h2, mul_assoc, hk, mul_add, mul_one] at h
      omega
    have hkodd : Odd k := by
      have : (2 ^ (E + 1) * 3 ^ (y + 1)) % 2 = 0 := by
        rw [pow_succ, mul_comm (2 ^ E) 2, mul_assoc]; omega
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨-, w, rfl, -⟩ := two_pow_mul_odd_eq_sq x hkodd hkz
    have h3 : (2 ^ (E + 1) * 3 ^ (y + 1)) % 3 = 0 := by
      rw [pow_succ 3]; rw [show 2 ^ (E + 1) * (3 ^ y * 3) = (2 ^ (E + 1) * 3 ^ y) * 3 by ring]
      omega
    have := sq_mod_three w
    omega
  · subst heq
    have h8 := three_pow_mod_eight (y + 1)
    by_cases hy : (y + 1) % 2 = 0
    · -- even exponent: `3^(y+1) - 1` would be a square one less than a square
      exfalso
      obtain ⟨b, hb⟩ : ∃ b, y + 1 = 2 * b := ⟨(y + 1) / 2, by omega⟩
      have hb1 : 1 ≤ b := by omega
      have h' := h
      rw [hb, pow_mul', pow_mul'] at h'
      have h3b : 3 ≤ 3 ^ b := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
      generalize hB : 3 ^ b = B at h' h3b
      have hA : 0 < (2 ^ b) ^ 2 := by positivity
      have hdvd : (2 ^ b) ^ 2 ∣ z ^ 2 := ⟨B ^ 2 - 1, by rw [Nat.mul_sub, mul_one]; omega⟩
      obtain ⟨w, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hdvd
      rw [mul_pow] at h'
      have hw : B ^ 2 = 1 + w ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left hA
        rw [h']
        ring
      have hlt : w < B := by nlinarith
      have : (w + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hlt 2
      nlinarith
    · simp only [hy, ↓reduceIte] at h8
      obtain ⟨k, hk⟩ : Odd (3 ^ (y + 1)) := Odd.pow (by decide)
      have hkodd : Odd k := by
        rw [hk] at h8
        exact Nat.odd_iff.mpr (by omega)
      have hkz : 2 ^ (y + 1 + 1) * k = z ^ 2 := by
        rw [hk, mul_add, mul_one] at h
        have : 2 ^ (y + 1) * (2 * k) = z ^ 2 := by omega
        rw [← this]
        ring
      obtain ⟨hev, v, rfl, hzv⟩ := two_pow_mul_odd_eq_sq (y + 1 + 1) hkodd hkz
      have hv : 2 * v ^ 2 + 1 = 3 ^ (y + 1) := by rw [hk]
      rcases (two_mul_sq_add_one_eq_three_pow_iff v (y + 1)).mp hv with h1 | h1 | h1 | h1 <;>
        simp only [Prod.mk.injEq] at h1
      · omega
      · obtain ⟨rfl, hy1⟩ := h1
        have hy0 : y = 0 := by omega
        subst hy0
        right; left
        norm_num at hzv
        exact ⟨rfl, rfl, hzv⟩
      · omega
      · obtain ⟨rfl, hy1⟩ := h1
        have hy0 : y = 4 := by omega
        subst hy0
        right; right; right; right
        norm_num at hzv
        exact ⟨rfl, rfl, hzv⟩
  · obtain ⟨E, rfl⟩ : ∃ E, x = y + 1 + (E + 1) := ⟨x - (y + 1) - 1, by omega⟩
    rw [pow_add 2 (y + 1) (E + 1)] at h
    have hge : 2 ^ (E + 1) ≤ 3 ^ (y + 1) := by
      by_contra hc
      push Not at hc
      have := Nat.mul_lt_mul_of_pos_left hc h2pos
      omega
    obtain ⟨k, hk⟩ : ∃ k, 3 ^ (y + 1) = 2 ^ (E + 1) + k := ⟨_, (Nat.add_sub_of_le hge).symm⟩
    have hkz : 2 ^ (y + 1) * k = z ^ 2 := by
      rw [hk, mul_add] at h
      omega
    have hkodd : Odd k := by
      have h2e : 2 ^ (E + 1) % 2 = 0 := by rw [pow_succ]; omega
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨hev, w, rfl, hzw⟩ := two_pow_mul_odd_eq_sq (y + 1) hkodd hkz
    rcases three_pow_eq_two_pow_add_sq hk with h1 | h1 | h1 | h1 | h1 <;>
      simp only [Prod.mk.injEq] at h1
    · omega
    · obtain ⟨-, hy, -⟩ := h1
      rw [hy] at hev
      exact absurd hev (by decide)
    · obtain ⟨-, hy, -⟩ := h1
      rw [hy] at hev
      exact absurd hev (by decide)
    · obtain ⟨hE, hy, rfl⟩ := h1
      have hE' : E = 2 := by omega
      have hy' : y = 1 := by omega
      subst hE' hy'
      right; right; left
      norm_num at hzw
      exact ⟨rfl, rfl, hzw⟩
    · obtain ⟨hE, hy, rfl⟩ := h1
      have hE' : E = 4 := by omega
      have hy' : y = 3 := by omega
      subst hE' hy'
      right; right; right; left
      norm_num at hzw
      exact ⟨rfl, rfl, hzw⟩

private lemma two_pow_add_five_le_three_pow {n : ℕ} (hn : 2 ≤ n) : 2 ^ n + 5 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- `2^x + 6^y = z^2` only for `(3, 0, 3)` and `(6, 2, 10)`. -/
private lemma two_pow_add_six_pow_eq_sq {x y z : ℕ} (h : 2 ^ x + 6 ^ y = z ^ 2) :
    (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (6, 2, 10) := by
  simp only [Prod.mk.injEq]
  rcases y with _ | y
  · left
    obtain ⟨rfl, rfl⟩ := (two_pow_add_one_eq_sq x z).mp (by simpa using h)
    exact ⟨rfl, rfl, rfl⟩
  rw [six_pow_eq] at h
  have h3o : 3 ^ (y + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  rcases lt_trichotomy x (y + 1) with hlt | heq | hgt
  · exfalso
    obtain ⟨E, hE⟩ : ∃ E, y + 1 = x + (E + 1) := ⟨y - x, by omega⟩
    have h2 : 2 ^ (y + 1) = 2 ^ x * 2 ^ (E + 1) := by rw [hE, pow_add]
    have hkz : 2 ^ x * (1 + 2 ^ (E + 1) * 3 ^ (y + 1)) = z ^ 2 := by
      rw [h2] at h
      rw [← h]
      ring
    have hkodd : Odd (1 + 2 ^ (E + 1) * 3 ^ (y + 1)) := by
      have : (2 ^ (E + 1) * 3 ^ (y + 1)) % 2 = 0 := by
        rw [pow_succ, mul_comm (2 ^ E) 2, mul_assoc]; omega
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨-, w, hw, -⟩ := two_pow_mul_odd_eq_sq x hkodd hkz
    -- `w^2 - 1 = 2^(E+1) 3^(y+1)` with `2^(E+1) ≤ 2^(y+1) < 3^(y+1)`
    have hE2 : 2 ^ (E + 1) ≤ 2 ^ (y + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h23 : 2 ^ (y + 1) < 3 ^ (y + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (E + 1) * 3 ^ (y + 1) := by positivity
    obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by
      rcases w with _ | w
      · simp at hw
      · omega⟩
    have hu : u * (u + 2) = 2 ^ (E + 1) * 3 ^ (y + 1) := by nlinarith
    have hu0 : 0 < u := by
      rcases u with _ | u
      · simp at hu
      · omega
    have hdvd : 3 ^ (y + 1) ∣ u * (u + 2) := ⟨2 ^ (E + 1), by rw [hu]; ring⟩
    by_cases h3 : 3 ∣ u + 2
    · have h3u : ¬ 3 ∣ u := by omega
      have hcop : Nat.Coprime (3 ^ (y + 1)) u :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3u)
      obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hdvd
      have hc0 : 0 < c := by
        rcases c with _ | c
        · simp at hc
        · omega
      have huc : u * c = 2 ^ (E + 1) := by
        have h3p : 0 < 3 ^ (y + 1) := by positivity
        apply Nat.eq_of_mul_eq_mul_left h3p
        calc 3 ^ (y + 1) * (u * c) = u * (3 ^ (y + 1) * c) := by ring
          _ = u * (u + 2) := by rw [hc]
          _ = 2 ^ (E + 1) * 3 ^ (y + 1) := hu
          _ = 3 ^ (y + 1) * 2 ^ (E + 1) := by ring
      have hcu : u ≤ u * c := Nat.le_mul_of_pos_right u hc0
      have hu3 : 3 ^ (y + 1) ≤ u + 2 := by
        rw [hc]; exact Nat.le_mul_of_pos_right _ hc0
      rcases y with _ | y
      · -- `y = 0`: then `x = 0`, `E = 0` and `w^2 = 7`
        have hE0 : E = 0 := by omega
        have hx0 : x = 0 := by omega
        subst hE0 hx0
        norm_num at hw
        have : u ≤ 2 := by nlinarith
        interval_cases u <;> omega
      · have := two_pow_add_five_le_three_pow (n := y + 1 + 1) (by omega)
        omega
    · have hcop : Nat.Coprime (3 ^ (y + 1)) (u + 2) :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)
      obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_right hdvd
      have hc0 : 0 < c := by
        rcases c with _ | c
        · simp at hc; omega
        · omega
      have huc : c * (u + 2) = 2 ^ (E + 1) := by
        have h3p : 0 < 3 ^ (y + 1) := by positivity
        apply Nat.eq_of_mul_eq_mul_left h3p
        calc 3 ^ (y + 1) * (c * (u + 2)) = (3 ^ (y + 1) * c) * (u + 2) := by ring
          _ = u * (u + 2) := by rw [hc]
          _ = 2 ^ (E + 1) * 3 ^ (y + 1) := hu
          _ = 3 ^ (y + 1) * 2 ^ (E + 1) := by ring
      have hu3 : 3 ^ (y + 1) ≤ u := by rw [hc]; exact Nat.le_mul_of_pos_right _ hc0
      have : u + 2 ≤ c * (u + 2) := Nat.le_mul_of_pos_left _ hc0
      omega
  · exfalso
    subst heq
    have h8 := three_pow_mod_eight (y + 1)
    by_cases hy : (y + 1) % 2 = 0
    · simp only [hy, ↓reduceIte] at h8
      obtain ⟨k, hk⟩ : ∃ k, 1 + 3 ^ (y + 1) = 2 * k := ⟨(1 + 3 ^ (y + 1)) / 2, by omega⟩
      have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
      have hkz : 2 ^ (y + 1 + 1) * k = z ^ 2 := by
        rw [← h, pow_succ, mul_assoc, ← hk]
        ring
      obtain ⟨hev, -⟩ := two_pow_mul_odd_eq_sq (y + 1 + 1) hkodd hkz
      rcases hev with ⟨m, hm⟩
      omega
    · simp only [hy, ↓reduceIte] at h8
      obtain ⟨k, hk⟩ : ∃ k, 1 + 3 ^ (y + 1) = 4 * k := ⟨(1 + 3 ^ (y + 1)) / 4, by omega⟩
      have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
      have hkz : 2 ^ (y + 1 + 2) * k = z ^ 2 := by
        rw [← h, pow_add, mul_assoc, show 2 ^ 2 * k = 4 * k by norm_num, ← hk]
        ring
      obtain ⟨hev, -⟩ := two_pow_mul_odd_eq_sq (y + 1 + 2) hkodd hkz
      rcases hev with ⟨m, hm⟩
      omega
  · obtain ⟨E, rfl⟩ : ∃ E, x = y + 1 + (E + 1) := ⟨x - (y + 1) - 1, by omega⟩
    rw [pow_add 2 (y + 1) (E + 1)] at h
    have hkz : 2 ^ (y + 1) * (2 ^ (E + 1) + 3 ^ (y + 1)) = z ^ 2 := by rw [← h]; ring
    have hkodd : Odd (2 ^ (E + 1) + 3 ^ (y + 1)) := by
      have h2e : 2 ^ (E + 1) % 2 = 0 := by rw [pow_succ]; omega
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨hev, w, hw, hzw⟩ := two_pow_mul_odd_eq_sq (y + 1) hkodd hkz
    rcases (Nat.two_pow_add_three_pow_eq_sq_iff (E + 1) (y + 1) w).mp hw with
      h1 | h1 | h1 <;> simp only [Prod.mk.injEq] at h1
    · omega
    · omega
    · obtain ⟨hE, hy, rfl⟩ := h1
      have hE' : E = 3 := by omega
      have hy' : y = 1 := by omega
      subst hE' hy'
      right
      norm_num at hzw
      exact ⟨rfl, rfl, hzw⟩

/-- **The exponential equations for the prime pair (2, 3).** The six equations
$(-1)^\alpha 2^x + (-1)^\beta (2^k \cdot 3)^y = z^2$ with $\alpha, \beta, k \in \{0, 1\}$ and
$\alpha\beta = 0$ have exactly the following solutions in natural numbers $x, y, z$, where the
equations are read in the integers. The equation $2^x + 3^y = z^2$ holds if and only if
$(x, y, z)$ is $(0, 1, 2)$, $(3, 0, 3)$ or $(4, 2, 5)$. The equation $2^x - 3^y = z^2$ holds if
and only if $(x, y, z)$ is $(0, 0, 0)$, $(1, 0, 1)$ or $(2, 1, 1)$. The equation
$-2^x + 3^y = z^2$ holds if and only if $(x, y, z)$ is $(0, 0, 0)$, $(1, 1, 1)$, $(1, 3, 5)$,
$(3, 2, 1)$ or $(5, 4, 7)$. The equation $2^x + 6^y = z^2$ holds if and only if $(x, y, z)$ is
$(3, 0, 3)$ or $(6, 2, 10)$. The equation $2^x - 6^y = z^2$ holds if and only if $(x, y, z)$ is
$(0, 0, 0)$ or $(1, 0, 1)$. The equation $-2^x + 6^y = z^2$ holds if and only if $(x, y, z)$ is
$(0, 0, 0)$, $(1, 1, 2)$, $(5, 2, 2)$, $(9, 4, 28)$ or $(5, 5, 88)$.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Theorem 10. -/
public theorem two_pow_three_pow_six_pow_eq_sq_solutions :
    (∀ x y z : ℕ, (2 : ℤ) ^ x + 3 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (4, 2, 5)) ∧
    (∀ x y z : ℕ, (2 : ℤ) ^ x - 3 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1) ∨ (x, y, z) = (2, 1, 1)) ∧
    (∀ x y z : ℕ, -(2 : ℤ) ^ x + 3 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (1, 3, 5) ∨
        (x, y, z) = (3, 2, 1) ∨ (x, y, z) = (5, 4, 7)) ∧
    (∀ x y z : ℕ, (2 : ℤ) ^ x + 6 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (6, 2, 10)) ∧
    (∀ x y z : ℕ, (2 : ℤ) ^ x - 6 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 1)) ∧
    (∀ x y z : ℕ, -(2 : ℤ) ^ x + 6 ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 1, 2) ∨ (x, y, z) = (5, 2, 2) ∨
        (x, y, z) = (9, 4, 28) ∨ (x, y, z) = (5, 5, 88)) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_,
    fun x y z => ?_⟩
  · rw [← Nat.two_pow_add_three_pow_eq_sq_iff]
    constructor <;> intro h
    · exact_mod_cast h
    · exact_mod_cast h
  · constructor
    · intro h
      exact two_pow_eq_three_pow_add_sq (by
        have : (2 : ℤ) ^ x = 3 ^ y + (z : ℤ) ^ 2 := by linarith
        exact_mod_cast this)
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  · constructor
    · intro h
      exact three_pow_eq_two_pow_add_sq (by
        have : (3 : ℤ) ^ y = 2 ^ x + (z : ℤ) ^ 2 := by linarith
        exact_mod_cast this)
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩) <;> norm_num
  · constructor
    · intro h
      exact two_pow_add_six_pow_eq_sq (by exact_mod_cast h)
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  · constructor
    · intro h
      exact two_pow_eq_six_pow_add_sq (by
        have : (2 : ℤ) ^ x = 6 ^ y + (z : ℤ) ^ 2 := by linarith
        exact_mod_cast this)
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  · constructor
    · intro h
      exact six_pow_eq_two_pow_add_sq (by
        have : (6 : ℤ) ^ y = 2 ^ x + (z : ℤ) ^ 2 := by linarith
        exact_mod_cast this)
    · simp only [Prod.mk.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩) <;> norm_num

end MetaMathlibExt
