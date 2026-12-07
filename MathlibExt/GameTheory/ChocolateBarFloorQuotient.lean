/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NimPassGrundy
public import Mathlib.Data.Fin.VecNotation
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

import Mathlib.Tactic.Ring

/-!
# P-positions of chocolate bars with floor-quotient height

When the divisor is `3` modulo `4`, the legal positions with zero nim-sum are exactly
those of Grundy number zero. A cut that lowers the height cannot preserve a zero nim-sum.
If the ordinary Nim cut to zero falls outside the bar, the proof finds a lower height at which
an axis cut clamps to a legal zero-nim-sum position.

## References

* Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of Two-Dimensional and
  Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025), Article G3, Theorem 8, p. 27.
  <https://math.colgate.edu/~integers/zg3/zg3.pdf>
* Ryohei Miyadera, Hikaru Manabe and Shunsuke Nakamura, *Previous Player's Positions of
  Impartial Three-Dimensional Chocolate-Bar Games*, Thai J. Math. 21 (2023), 717–732.
  The preprint (<https://arxiv.org/abs/2205.11884>) gives the floor-quotient case in Section 2.
-/

namespace MetaMathlibExt

private theorem xor_add_twice_and (a b : ℕ) :
    (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      simp
    have hhigh := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2)
    have hlow : (a ^^^ b) % 2 + 2 * ((a &&& b) % 2) = a % 2 + b % 2 := by
      have hx : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 :=
        Nat.xor_mod_two_pow (n := 1)
      have hy : (a &&& b) % 2 = a % 2 &&& b % 2 :=
        Nat.and_mod_two_pow (n := 1)
      rw [hx, hy]
      rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;>
        rw [h, h'] <;> decide
    have hx := Nat.mod_add_div (a ^^^ b) 2
    have hy := Nat.mod_add_div (a &&& b) 2
    rw [Nat.xor_div_two] at hx
    rw [Nat.and_div_two] at hy
    have ha' := Nat.mod_add_div a 2
    have hb := Nat.mod_add_div b 2
    omega

/-- Find the highest differing bit, phrased in terms of binary quotients. -/
private theorem exists_binary_split (y z : ℕ) (hz : z < y) :
    ∃ i : ℕ, z / (2 ^ i * 2) = y / (2 ^ i * 2) ∧ z / 2 ^ i < y / 2 ^ i := by
  induction y using Nat.strong_induction_on generalizing z with
  | ind y ih =>
    by_cases h : z / 2 = y / 2
    · exact ⟨0, by simpa using h, by simpa using hz⟩
    have hlt : z / 2 < y / 2 := lt_of_le_of_ne (Nat.div_le_div_right hz.le) h
    obtain ⟨i, hi, hi'⟩ := ih (y / 2) (Nat.div_lt_self (by omega) (by decide)) (z / 2) hlt
    refine ⟨i + 1, ?_, ?_⟩
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at hi
      simpa only [pow_succ, Nat.mul_left_comm (2 : ℕ), Nat.mul_assoc] using hi
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul] at hi'
      simpa only [pow_succ, Nat.mul_comm (2 : ℕ)] using hi'

private theorem xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 :=
  Nat.xor_mod_two_pow (n := 1)

/-- At the highest differing bit, the XOR mask must have bit zero if it preserves order. -/
private theorem binary_split_data {x z y i : ℕ}
    (hs : z / (2 ^ i * 2) = y / (2 ^ i * 2)) (hs' : z / 2 ^ i < y / 2 ^ i)
    (hx : (x ^^^ z) < (x ^^^ y)) :
    z % (2 ^ i * 2) < 2 ^ i ∧ 2 ^ i ≤ y % (2 ^ i * 2) ∧
      x % (2 ^ i * 2) < 2 ^ i := by
  let B : ℕ := 2 ^ i
  change z / (B * 2) = y / (B * 2) at hs
  change z / B < y / B at hs'
  change z % (B * 2) < B ∧ B ≤ y % (B * 2) ∧ x % (B * 2) < B
  have hB : 0 < B := Nat.pow_pos (by decide)
  have hsdiv : z / B / 2 = y / B / 2 := by simpa only [Nat.div_div_eq_div_mul] using hs
  have hz0 : z / B % 2 = 0 := by omega
  have hy1 : y / B % 2 = 1 := by omega
  have hout : (x / B ^^^ z / B) ≤ (x / B ^^^ y / B) := by
    have h := Nat.div_le_div_right (c := 2 ^ i) hx.le
    simpa only [Nat.xor_div_two_pow] using h
  have houtdiv : (x / B ^^^ z / B) / 2 = (x / B ^^^ y / B) / 2 := by
    simp only [Nat.xor_div_two, hsdiv]
  have hx0 : x / B % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (x / B) with h | h
    · exact h
    have hza := xor_mod_two (x / B) (z / B)
    have hya := xor_mod_two (x / B) (y / B)
    rw [h, hz0] at hza
    rw [h, hy1] at hya
    change (x / B ^^^ z / B) % 2 = 1 at hza
    change (x / B ^^^ y / B) % 2 = 0 at hya
    omega
  have hzq : z % (B * 2) / B = 0 := by rw [Nat.mod_mul_right_div_self, hz0]
  have hyq : y % (B * 2) / B = 1 := by rw [Nat.mod_mul_right_div_self, hy1]
  have hxq : x % (B * 2) / B = 0 := by rw [Nat.mod_mul_right_div_self, hx0]
  refine ⟨?_, ?_, ?_⟩
  · have h := (Nat.div_lt_iff_lt_mul hB).mp (show z % (B * 2) / B < 1 by omega)
    simpa only [Nat.one_mul] using h
  · have h := (Nat.le_div_iff_mul_le hB).mp (show 1 ≤ y % (B * 2) / B by omega)
    simpa only [Nat.one_mul] using h
  · have h := (Nat.div_lt_iff_lt_mul hB).mp (show x % (B * 2) / B < 1 by omega)
    simpa only [Nat.one_mul] using h

/-- The strict clamp cannot go from a saturated input to a larger legal
input when the XOR order is also strict and the divisor is 3 modulo 4. -/
private theorem xor_strict_clamp {k x z y : ℕ} (hk : k % 4 = 3) (hzy : z < y)
    (hxy : (x ^^^ z) < (x ^^^ y)) (hy : y ≤ ((x ^^^ y) + x) / k) :
    z ≠ ((x ^^^ z) + x) / k := by
  intro hz
  let m : ℕ := k / 2
  let L (t : ℕ) : ℕ := m * t + (x &&& t)
  have hm : m % 2 = 1 := by dsimp [m]; omega
  have hkform : k = 2 * m + 1 := by dsimp [m]; omega
  have hkpos : 0 < k := by omega
  have hmul (t : ℕ) : t * k + 2 * (x &&& t) = 2 * L t + t := by
    dsimp [L]
    rw [hkform]
    ring
  have hadd (t : ℕ) : ((x ^^^ t) + x) + 2 * (x &&& t) = 2 * x + t := by
    have := xor_add_twice_and x t
    omega
  have hlegal : L y ≤ x := by
    have h := (Nat.le_div_iff_mul_le hkpos).mp hy
    have := hmul y
    have := hadd y
    omega
  have hsat : x ≤ L z + m := by
    have h : ((x ^^^ z) + x) < (z + 1) * k := by
      apply (Nat.div_lt_iff_lt_mul hkpos).mp
      rw [← hz]
      omega
    rw [Nat.add_mul, Nat.one_mul] at h
    have := hmul z
    have := hadd z
    omega
  obtain ⟨i, hs, hs'⟩ := exists_binary_split y z hzy
  obtain ⟨hzlo, hyhi, hxlo⟩ := binary_split_data hs hs' hxy
  let B : ℕ := 2 ^ i
  let D : ℕ := B * 2
  change z / D = y / D at hs
  change z % D < B at hzlo
  change B ≤ y % D at hyhi
  change x % D < B at hxlo
  -- The common prefix contributes a multiple of D to both values of L.
  let a : ℕ := m * (z / D) + (x / D &&& z / D)
  let A : ℕ := D * a
  have hsplit (t : ℕ) (ht : t / D = z / D) :
      L t = A + (m * (t % D) + (x % D &&& t % D)) := by
    have hD : D = 2 ^ (i + 1) := by simp [D, B, pow_succ]
    have handdiv : (x &&& t) / D = x / D &&& t / D := by
      rw [hD]
      exact Nat.and_div_two_pow
    have handmod : (x &&& t) % D = x % D &&& t % D := by
      rw [hD]
      exact Nat.and_mod_two_pow
    calc
      L t = m * (D * (t / D) + t % D) +
          (D * ((x &&& t) / D) + (x &&& t) % D) := by
        rw [Nat.div_add_mod, Nat.div_add_mod]
      _ = A + (m * (t % D) + (x % D &&& t % D)) := by
        rw [handdiv, handmod, ht]
        dsimp [A, a]
        ring
  have hzsplit := hsplit z rfl
  have hysplit := hsplit y hs.symm
  have hlow : A + m * B ≤ x := by
    have := Nat.mul_le_mul_left m hyhi
    omega
  have hhigh : x < A + (m + 1) * B := by
    have hzmul : m * (z % D) + m ≤ m * B := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left m (by omega)
    have hzand : (x % D &&& z % D) < B :=
      lt_of_le_of_lt Nat.and_le_left hxlo
    rw [Nat.add_mul, Nat.one_mul]
    omega
  let R := x - A
  have hR : R + A = x := by dsimp [R]; omega
  have hRquot : R / B = m := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  have hRmod : R % D = x % D := by
    rw [← hR]
    exact (Nat.add_mul_mod_self_left R D a).symm
  have hres : R % D / B = 0 := Nat.div_eq_of_lt (hRmod ▸ hxlo)
  change R % (B * 2) / B = 0 at hres
  rw [Nat.mod_mul_right_div_self, hRquot, hm] at hres
  exact Nat.noConfusion hres

private theorem bit_value (b : Bool) (n : ℕ) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> rfl

private theorem bit_split (n : ℕ) : Nat.bit (n.testBit 0) (n / 2) = n := by
  rw [bit_value, Nat.testBit_zero]
  have h := Nat.mod_add_div n 2
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  by_cases he : n % 2 = 1
  · simp [he] at ⊢
    omega
  · simp [he] at ⊢
    omega

private theorem and_join (i x q r : ℕ) (hr : r < 2 ^ i) :
    x &&& (r + 2 ^ i * q) = ((x % 2 ^ i) &&& r) + 2 ^ i * ((x / 2 ^ i) &&& q) := by
  have hb : 0 < (2 : ℕ) ^ i := Nat.two_pow_pos i
  calc
    _ = (x &&& (r + 2 ^ i * q)) % 2 ^ i + 2 ^ i * ((x &&& (r + 2 ^ i * q)) / 2 ^ i) :=
      (Nat.mod_add_div _ _).symm
    _ = _ := by
      rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, Nat.zero_add]

private theorem low_and_ones (i x : ℕ) : (x % 2 ^ i) &&& (2 ^ i - 1) = x % 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (j < i) <;> cases x.testBit j <;> rfl

private theorem and_zero (x : ℕ) : x &&& 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land]
  simp

private theorem succ_odd_block (z : ℕ) : ∃ i q : ℕ, z + 1 = 2 ^ i * (2 * q + 1) := by
  induction z using Nat.binaryRec with
  | zero => exact ⟨0, 0, rfl⟩
  | bit b n ih =>
    cases b
    · exact ⟨0, n, by simp [bit_value]⟩
    · obtain ⟨i, q, h⟩ := ih
      refine ⟨i + 1, q, ?_⟩
      calc
        Nat.bit true n + 1 = 2 * (n + 1) := by rw [bit_value]; rfl
        _ = 2 ^ (i + 1) * (2 * q + 1) := by rw [h, pow_succ]; ring

private def cost (m x t : ℕ) : ℕ := m * t + (x &&& t)

private theorem numerator_balance (m x t : ℕ) :
    x + (x ^^^ t) + 2 * cost m x t = t * (2 * m + 1) + 2 * x := by
  unfold cost
  calc
    _ = x + ((x ^^^ t) + 2 * (x &&& t)) + 2 * (m * t) := by omega
    _ = _ := by rw [xor_add_twice_and]; ring

private theorem legal_iff (m x t : ℕ) :
    t ≤ (x + (x ^^^ t)) / (2 * m + 1) ↔ cost m x t ≤ x := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * m + 1)]
  have h := numerator_balance m x t
  omega

private theorem upper_iff (m x t : ℕ) :
    (x + (x ^^^ t)) / (2 * m + 1) < t + 1 ↔ x ≤ cost m x t + m := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * m + 1), Nat.add_mul, Nat.one_mul]
  have h := numerator_balance m x t
  omega

/-- At a legal-to-illegal transition, the quotient at the legal endpoint is that endpoint. -/
private theorem quotient_eq_of_transition (k x z : ℕ) (hk : k % 4 = 3)
    (hlegal : z ≤ (x + (x ^^^ z)) / k)
    (hnext : z + 1 > (x + (x ^^^ (z + 1))) / k) :
    (x + (x ^^^ z)) / k = z := by
  let j := k / 4
  let m := 2 * j + 1
  have hkm : k = 2 * m + 1 := by
    have h := Nat.mod_add_div k 4
    dsimp [m, j]
    omega
  rw [hkm] at hlegal hnext ⊢
  have hn : x < cost m x (z + 1) := by
    by_contra h
    exact (not_le_of_gt hnext) ((legal_iff m x (z + 1)).mpr (by omega))
  suffices hs : x ≤ cost m x z + m by
    have h := (upper_iff m x z).mpr hs
    omega
  obtain ⟨i, q, hzi⟩ := succ_odd_block z
  set B : ℕ := 2 ^ i with hBi
  have hB : 0 < B := hBi.symm ▸ Nat.two_pow_pos i
  have hz : z = (B - 1) + B * (2 * q) := by
    have h : B * (2 * q + 1) = B * (2 * q) + B := by ring
    omega
  let r := x % B
  let u := x / B / 2
  let a := (x / B).testBit 0
  have ha : Nat.bit a u = x / B := bit_split (x / B)
  have hx : x = r + B * (2 * u + a.toNat) := by
    rw [← bit_value, ha]
    exact (Nat.mod_add_div x B).symm
  have hlow : (x / B) &&& (2 * q) = 2 * (u &&& q) := by
    change (x / B) &&& Nat.bit false q = _
    rw [← ha, Nat.land_bit]
    cases a <;> rfl
  have hhigh : (x / B) &&& (2 * q + 1) = 2 * (u &&& q) + a.toNat := by
    change (x / B) &&& Nat.bit true q = _
    rw [← ha, Nat.land_bit]
    cases a <;> rfl
  have hmask₀ : x &&& ((B - 1) + B * (2 * q)) = r + B * (2 * (u &&& q)) := by
    have hj := and_join i x (2 * q) (B - 1) (by rw [← hBi]; omega)
    rw [← hBi] at hj
    rw [hj, hlow]
    simp only [r, hBi, low_and_ones]
  have hmask₁ : x &&& (B * (2 * q + 1)) = B * (2 * (u &&& q) + a.toNat) := by
    have hj := and_join i x (2 * q + 1) 0 (by rw [← hBi]; exact hB)
    rw [← hBi, Nat.zero_add, and_zero, Nat.zero_add, hhigh] at hj
    exact hj
  let n := m * q + (u &&& q)
  let P := B * (2 * n)
  have hfirst : cost m x z = P + m * (B - 1) + r := by
    rw [cost, hz, hmask₀]
    dsimp [P, n]
    ring
  have hsecond : cost m x (z + 1) = P + B * (m + a.toNat) := by
    rw [cost, hzi, hmask₁]
    dsimp [P, n]
    ring
  rw [hsecond] at hn
  rw [hfirst]
  have hmB : m * (B - 1) + m = m * B := by
    calc
      _ = m * ((B - 1) + 1) := by ring
      _ = _ := by congr 1; omega
  cases hb : a
  · have hab : a.toNat = 0 := by rw [hb]; rfl
    rw [hab, Nat.add_zero] at hn
    rw [Nat.mul_comm B m] at hn
    omega
  · have hab : a.toNat = 1 := by rw [hb]; rfl
    rw [hab] at hx hn
    have hn' : x < B * (2 * (n + j + 1)) := by
      have he : P + B * (m + 1) = B * (2 * (n + j + 1)) := by
        dsimp [P, m]
        ring
      exact he ▸ hn
    have hcmp : B * (2 * u + 1) < B * (2 * (n + j + 1)) := by omega
    have hu' : 2 * u + 1 < 2 * (n + j + 1) :=
      Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.mul_comm B] using hcmp)
    have hcmp' := Nat.mul_le_mul_left B (show 2 * u + 1 ≤ 2 * (n + j) + 1 by omega)
    have he : B * (2 * (n + j) + 1) = P + m * B := by
      dsimp [P, m]
      ring
    rw [he] at hcmp'
    omega

private theorem xor_prefix_window (y s : ℕ) (hys : y < s) :
    ∃ n : ℕ,
      let p := (y / 2 ^ (n + 1)) * 2 ^ (n + 1)
      p ≤ y ∧ y / 2 ^ (n + 1) = s / 2 ^ (n + 1) ∧
      y / 2 ^ n < s / 2 ^ n ∧
      (∀ z, p ≤ z → z ≤ y → z / 2 ^ n = y / 2 ^ n) := by
  let n := (y ^^^ s).log2
  let B : ℕ := 2 ^ n
  let D : ℕ := 2 ^ (n + 1)
  let p := (y / D) * D
  have hne : y ^^^ s ≠ 0 := fun h => hys.ne (Nat.xor_eq_zero_iff.mp h)
  have hBpos : 0 < B := Nat.two_pow_pos n
  have hpow : D = B * 2 := Nat.pow_succ 2 n
  have hlog : B ≤ y ^^^ s ∧ y ^^^ s < D := (Nat.log2_eq_iff hne).mp rfl
  have hD : y / D = s / D := by
    apply Nat.xor_eq_zero_iff.mp
    change y / 2 ^ (n + 1) ^^^ s / 2 ^ (n + 1) = 0
    rw [← Nat.xor_div_two_pow]
    exact Nat.div_eq_of_lt hlog.2
  have hB : y / B < s / B := by
    apply lt_of_le_of_ne (Nat.div_le_div_right hys.le)
    intro heq
    have hz : (y ^^^ s) / B = 0 := by
      change (y ^^^ s) / 2 ^ n = 0
      rw [Nat.xor_div_two_pow, ← heq, Nat.xor_self]
    exact (Nat.ne_of_gt (Nat.div_pos hlog.1 hBpos)) hz
  have hdiv (a : ℕ) : a / B / 2 = a / D := by
    rw [Nat.div_div_eq_div_mul, hpow]
  have hy2 := hdiv y
  have hs2 := hdiv s
  have hylow : y / B = 2 * (y / D) := by omega
  have hpB : p / B = y / B := by
    calc
      p / B = ((y / D) * (B * 2)) / B :=
        congrArg (· / B) (congrArg ((y / D) * ·) hpow)
      _ = ((2 * (y / D)) * B) / B := by
        congr 1
        ac_rfl
      _ = 2 * (y / D) := Nat.mul_div_cancel _ hBpos
      _ = y / B := hylow.symm
  refine ⟨n, Nat.div_mul_le_self _ _, hD, hB, ?_⟩
  intro z hpz hzy
  exact le_antisymm (Nat.div_le_div_right hzy)
    (hpB ▸ Nat.div_le_div_right hpz)

private theorem dyadic_floor_prefix (w x y k n : ℕ)
    (hk : k % 4 = 3) (hy : y ≤ (w + x) / k)
    (hprefix : (w ^^^ x) / 2 ^ n = y / 2 ^ n)
    (a b : ℕ) (ha : a / 2 ^ n = w / 2 ^ n) (hb : b / 2 ^ n = x / 2 ^ n) :
    (y / 2 ^ n) * 2 ^ n ≤ (a + b) / k := by
  let D : ℕ := 2 ^ n
  let q := y / D
  change a / D = w / D at ha
  change b / D = x / D at hb
  change q * D ≤ (a + b) / k
  have hD : 0 < D := Nat.two_pow_pos n
  have hkpos : 0 < k := by omega
  have hp : q * D ≤ y := Nat.div_mul_le_self _ _
  have hsum : (q * D) * k ≤ w + x :=
    (Nat.mul_le_mul_right k hp).trans ((Nat.le_div_iff_mul_le hkpos).mp hy)
  have hlower : q * k ≤ (w + x) / D := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    calc
      (q * k) * D = (q * D) * k := by ac_rfl
      _ ≤ w + x := hsum
  have hupper : (w + x) / D ≤ w / D + x / D + 1 := by
    rw [Nat.add_div hD]
    split <;> omega
  have hxor : w / D ^^^ x / D = q := by
    change w / 2 ^ n ^^^ x / 2 ^ n = y / 2 ^ n
    rw [← Nat.xor_div_two_pow, hprefix]
  have hpar : (w / D + x / D) % 2 = (q * k) % 2 := by
    have hodd : k % 2 = 1 := by omega
    rw [← Nat.xor_mod_two_eq, hxor, Nat.mul_mod]
    simp [hodd]
  have hprefsum : q * k ≤ w / D + x / D := by omega
  apply (Nat.le_div_iff_mul_le hkpos).mpr
  calc
    (q * D) * k = (q * k) * D := by ac_rfl
    _ ≤ (a / D + b / D) * D := Nat.mul_le_mul_right D (by simpa [ha, hb] using hprefsum)
    _ = a / D * D + b / D * D := Nat.add_mul ..
    _ ≤ a + b := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

private theorem clamped_reduction (w x y k p : ℕ)
    (hsat : ∀ z, z ≤ (x + (x ^^^ z)) / k →
      (x + (x ^^^ (z + 1))) / k < z + 1 → (x + (x ^^^ z)) / k = z)
    (hpy : p ≤ y) (hp : p ≤ (x + (x ^^^ p)) / k)
    (hred : ∀ z, p ≤ z → z ≤ y → x ^^^ z < w) :
    ∃ w', w' < w ∧ w' ^^^ x ^^^ min y ((w' + x) / k) = 0 := by
  let cap (z : ℕ) := (x + (x ^^^ z)) / k
  have hex (z : ℕ) (hpz : p ≤ z) (hzy : z ≤ y) (hz : min y (cap z) = z) :
      ∃ w', w' < w ∧ w' ^^^ x ^^^ min y ((w' + x) / k) = 0 := by
    refine ⟨x ^^^ z, hred z hpz hzy, ?_⟩
    rw [Nat.add_comm (x ^^^ z) x]
    change (x ^^^ z) ^^^ x ^^^ min y (cap z) = 0
    rw [hz, Nat.xor_comm x z, Nat.xor_assoc z x x, Nat.xor_self x,
      Nat.xor_zero z, Nat.xor_self z]
  by_cases hy : y ≤ cap y
  · exact hex y hpy le_rfl (min_eq_left hy)
  · have hbad : ∃ t, p ≤ t ∧ cap t < t := ⟨y, hpy, Nat.lt_of_not_ge hy⟩
    let t := Nat.find hbad
    have ht : p ≤ t ∧ cap t < t := Nat.find_spec hbad
    have hty : t ≤ y := Nat.find_min' hbad ⟨hpy, Nat.lt_of_not_ge hy⟩
    have hpt : p < t := by
      apply lt_of_le_of_ne ht.1
      intro heq
      exact (Nat.not_lt_of_ge hp) (heq ▸ ht.2)
    let z := t - 1
    have hzt : z + 1 = t := by omega
    have hpz : p ≤ z := by omega
    have hzb : z ≤ cap z := by
      apply Nat.le_of_not_gt
      intro hbadz
      exact Nat.find_min hbad (show z < t by omega) ⟨hpz, hbadz⟩
    have hsat' : cap z = z := hsat z hzb (by simpa only [hzt] using ht.2)
    have hzy : z ≤ y := by omega
    exact hex z hpz hzy (by rw [hsat', min_eq_right hzy])

private theorem oriented_reduction (w x y k n : ℕ) (hk : k % 4 = 3)
    (hy : y ≤ (w + x) / k)
    (hsat : ∀ z, z ≤ (x + (x ^^^ z)) / k →
      (x + (x ^^^ (z + 1))) / k < z + 1 → (x + (x ^^^ z)) / k = z)
    (hprefix : (w ^^^ x) / 2 ^ (n + 1) = y / 2 ^ (n + 1))
    (hpy : (y / 2 ^ (n + 1)) * 2 ^ (n + 1) ≤ y)
    (hwindow : ∀ z, (y / 2 ^ (n + 1)) * 2 ^ (n + 1) ≤ z → z ≤ y →
      z / 2 ^ n = y / 2 ^ n)
    (hcut : y / 2 ^ n ^^^ x / 2 ^ n < w / 2 ^ n) :
    ∃ w', w' < w ∧ w' ^^^ x ^^^ min y ((w' + x) / k) = 0 := by
  let p := (y / 2 ^ (n + 1)) * 2 ^ (n + 1)
  have hpD : p / 2 ^ (n + 1) = y / 2 ^ (n + 1) :=
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  have ha : (x ^^^ p) / 2 ^ (n + 1) = w / 2 ^ (n + 1) := by
    rw [Nat.xor_div_two_pow, hpD, ← hprefix, Nat.xor_div_two_pow,
      Nat.xor_comm (w / 2 ^ (n + 1)), Nat.xor_xor_cancel_left]
  have hp : p ≤ (x + (x ^^^ p)) / k :=
    dyadic_floor_prefix w x y k (n + 1) hk hy hprefix (x ^^^ p) x ha rfl |>.trans_eq
      (congrArg (· / k) (Nat.add_comm _ _))
  apply clamped_reduction w x y k p hsat hpy hp
  intro z hpz hzy
  by_contra! hnot
  have hlt : (x ^^^ z) / 2 ^ n < w / 2 ^ n := by
    rw [Nat.xor_div_two_pow, hwindow z hpz hzy, Nat.xor_comm]
    exact hcut
  exact (Nat.not_lt_of_ge (Nat.div_le_div_right hnot)) hlt

/-- If the base XOR exceeds the legal height, a strict base cut followed by the
floor clamp gives an XOR-zero position, assuming one-step saturation. -/
private theorem exists_xor_zero_clamped_follower (w x y k : ℕ)
    (hk : k % 4 = 3) (hy : y ≤ (w + x) / k)
    (hge : y ≤ w ^^^ x) (hne : w ^^^ x ≠ y)
    (hsat : ∀ a z : ℕ, z ≤ (a + (a ^^^ z)) / k →
      (a + (a ^^^ (z + 1))) / k < z + 1 → (a + (a ^^^ z)) / k = z) :
    (∃ w', w' < w ∧ w' ^^^ x ^^^ min y ((w' + x) / k) = 0) ∨
    (∃ x', x' < x ∧ w ^^^ x' ^^^ min y ((w + x') / k) = 0) := by
  obtain ⟨n, hpy, hpref, hsplit, hwindow⟩ :=
    xor_prefix_window y (w ^^^ x) (lt_of_le_of_ne hge hne.symm)
  rw [Nat.xor_div_two_pow] at hsplit
  obtain hleft | hright := Nat.lt_xor_cases hsplit
  · exact Or.inl (oriented_reduction w x y k n hk hy (hsat x) hpref.symm hpy hwindow hleft)
  · right
    have hy' : y ≤ (x + w) / k := by simpa only [Nat.add_comm x w] using hy
    have hpref' : (x ^^^ w) / 2 ^ (n + 1) = y / 2 ^ (n + 1) := by
      simpa only [Nat.xor_comm x w] using hpref.symm
    obtain ⟨x', hx', hz⟩ :=
      oriented_reduction x w y k n hk hy' (hsat w) hpref' hpy hwindow hright
    exact ⟨x', hx', by simpa only [Nat.xor_comm x' w, Nat.add_comm x' w] using hz⟩

private theorem xor_zero_ne_cut {k a u y : ℕ} (hk : k % 4 = 3) {w : ℕ}
    (hy : y ≤ (w + a) / k) (hzero : w ^^^ a ^^^ y = 0) (hu : u < w) :
    u ^^^ a ^^^ min ((u + a) / k) y ≠ 0 := by
  intro h
  let z := min ((u + a) / k) y
  change u ^^^ a ^^^ z = 0 at h
  have hw : w = a ^^^ y := by
    have e := Nat.xor_eq_zero_iff.mp hzero
    rw [← e, Nat.xor_comm w a, Nat.xor_xor_cancel_left]
  have hu' : u = a ^^^ z := by
    have e := Nat.xor_eq_zero_iff.mp h
    rw [← e, Nat.xor_comm u a, Nat.xor_xor_cancel_left]
  have hzy : z < y := lt_of_le_of_ne (min_le_right ..) (fun e ↦ hu.ne (by rw [hu', e, hw]))
  have hcap : z = (u + a) / k := by
    dsimp [z] at hzy ⊢
    exact min_eq_left (by omega)
  rw [hw] at hy hu
  rw [hu'] at hu hcap
  exact xor_strict_clamp hk hzy hu hy hcap

private theorem floorQuotient_grundy_zero_iff_of_moves (k : ℕ)
    (hNo : ∀ w x y, y ≤ (w + x) / k → w ^^^ x ^^^ y = 0 →
      (∀ u < w, u ^^^ x ^^^ min ((u + x) / k) y ≠ 0) ∧
      (∀ v < x, w ^^^ v ^^^ min ((w + v) / k) y ≠ 0))
    (hYes : ∀ w x y, y ≤ (w + x) / k → w ^^^ x ^^^ y ≠ 0 →
      (∃ u < w, u ^^^ x ^^^ min ((u + x) / k) y = 0) ∨
      (∃ v < x, w ^^^ v ^^^ min ((w + v) / k) y = 0) ∨
      w ^^^ x < y)
    (w x y : ℕ) (hy : y ≤ (w + x) / k) :
    heightChocolateBarGrundy (fun v ↦ (v 0 + v 1) / k) ![w, x] y = 0 ↔
      w ^^^ x ^^^ y = 0 := by
  let F : (Fin 2 → ℕ) → ℕ := fun v ↦ (v 0 + v 1) / k
  change heightChocolateBarGrundy F ![w, x] y = 0 ↔ _
  have hleft (u : ℕ) (hu : u < w) :
      heightChocolateBarGrundy F ![u, x] (min ((u + x) / k) y) = 0 ↔
        u ^^^ x ^^^ min ((u + x) / k) y = 0 :=
    floorQuotient_grundy_zero_iff_of_moves k hNo hYes u x _ (min_le_left ..)
  have hright (v : ℕ) (hv : v < x) :
      heightChocolateBarGrundy F ![w, v] (min ((w + v) / k) y) = 0 ↔
        w ^^^ v ^^^ min ((w + v) / k) y = 0 :=
    floorQuotient_grundy_zero_iff_of_moves k hNo hYes w v _ (min_le_left ..)
  have hheight (a : ℕ) (ha : a < y) : heightChocolateBarGrundy F ![w, x] a = 0 ↔
      w ^^^ x ^^^ a = 0 :=
    floorQuotient_grundy_zero_iff_of_moves k hNo hYes w x a (ha.le.trans hy)
  have upd0 (u : ℕ) : Function.update ![w, x] (0 : Fin 2) u = ![u, x] := by
    funext i
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have upd1 (v : ℕ) : Function.update ![w, x] (1 : Fin 2) v = ![w, v] := by
    funext i
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heightChocolateBarGrundy_eq]
  classical
  let missing := {m | (∀ i u, u < (![w, x] : Fin 2 → ℕ) i →
        heightChocolateBarGrundy F (Function.update ![w, x] i u)
          (min (F (Function.update ![w, x] i u)) y) ≠ m) ∧
      ∀ a, a < y → heightChocolateBarGrundy F ![w, x] a ≠ m}
  change sInf missing = 0 ↔ _
  have hs : missing.Nonempty := by
    let seen := (Finset.univ.biUnion fun i : Fin 2 => (Finset.range (![w, x] i)).image fun u =>
      heightChocolateBarGrundy F (Function.update ![w, x] i u)
        (min (F (Function.update ![w, x] i u)) y)) ∪
      (Finset.range y).image (heightChocolateBarGrundy F ![w, x])
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset seen
    refine ⟨m, ?_, ?_⟩
    · intro i u hu heq
      exact hm (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, heq⟩⟩))
    · intro a ha heq
      exact hm (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, heq⟩))
  constructor
  · intro hz
    by_contra hn
    have hmem : 0 ∈ missing := hz ▸ Nat.sInf_mem hs
    rcases hYes w x y hy hn with ⟨u, hu, h⟩ | ⟨v, hv, h⟩ | ha
    · exact hmem.1 0 u hu (by rw [upd0]; exact (hleft u hu).mpr h)
    · exact hmem.1 1 v hv (by rw [upd1]; exact (hright v hv).mpr h)
    · exact hmem.2 _ ha ((hheight _ ha).mpr (Nat.xor_self _))
  · intro hz
    obtain ⟨h0, h1⟩ := hNo w x y hy hz
    have hm : 0 ∈ missing := by
      refine ⟨?_, ?_⟩
      · intro i u hu he
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
        rcases hi with rfl | rfl
        · rw [upd0] at he
          exact h0 u hu ((hleft u hu).mp he)
        · rw [upd1] at he
          exact h1 u hu ((hright u hu).mp he)
      · intro a ha he
        exact ha.ne (Nat.xor_right_injective (((hheight a ha).mp he).trans hz.symm))
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le hm)
termination_by w + x + y
decreasing_by
  · have := min_le_right ((u + x) / k) y
    omega
  · have := min_le_right ((w + v) / k) y
    omega
  · omega

/-- **P-positions of a three-dimensional chocolate bar with floor-quotient height.** Let $k$ be a
natural number with $k \equiv 3 \pmod 4$, and let $F(w, x) = \lfloor (w + x) / k \rfloor$. For
all $w, x, y \in \mathbb{N}$ with $y \le F(w, x)$, the three-dimensional chocolate bar
$\mathrm{CB}(F, w, x, y)$ has Grundy number $0$ (is a P-position) if and only if
$w \oplus x \oplus y = 0$, where $\oplus$ denotes nim-sum (bitwise exclusive or).

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Theorem 8 (`integers-2025-G3-thm-8`). -/
public theorem heightChocolateBarGrundy_add_div_eq_zero_iff {k : ℕ} (hk : k % 4 = 3)
    {w x y : ℕ} (hy : y ≤ (w + x) / k) :
    heightChocolateBarGrundy (fun v ↦ (v 0 + v 1) / k) ![w, x] y = 0 ↔ w ^^^ x ^^^ y = 0 := by
  refine floorQuotient_grundy_zero_iff_of_moves k ?_ ?_ w x y hy
  · intro a b c hc hz
    refine ⟨fun u hu ↦ xor_zero_ne_cut hk hc hz hu, ?_⟩
    intro v hv
    have hc' : c ≤ (b + a) / k := by simpa only [Nat.add_comm b a] using hc
    have hz' : b ^^^ a ^^^ c = 0 := by simpa only [Nat.xor_comm b a] using hz
    simpa only [Nat.add_comm v a, Nat.xor_comm v a] using xor_zero_ne_cut hk hc' hz' hv
  · intro a b c hc hn
    by_cases ht : a ^^^ b < c
    · exact Or.inr (Or.inr ht)
    have hne : a ^^^ b ≠ c := fun he ↦ hn (Nat.xor_eq_zero_iff.mpr he)
    obtain h | h := exists_xor_zero_clamped_follower a b c k hk hc (Nat.le_of_not_gt ht)
      hne (fun t z hz hz' ↦ quotient_eq_of_transition k t z hk hz hz')
    · exact Or.inl (by simpa only [min_comm c] using h)
    · exact Or.inr (Or.inl (by simpa only [min_comm c] using h))

end MetaMathlibExt
