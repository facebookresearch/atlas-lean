/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.ZMod.LocalRing
import MathlibExt.NumberTheory.RepetendTable.PrimePowerValuation

/-!
# Class C matched columns of repetend tables

For a prime `p` with `p % 6 = 1`, suppose `0 < j`, `2 * j ≤ i`, and `b` has order
`6 * p ^ j` modulo `n = p ^ i`. The indices `d, e < 6 * p ^ j` satisfy
`d ≡ b ^ 2`, `e ≡ b ^ 4` modulo `p ^ j`, and both are congruent to `4` modulo `6`.
The rows are the bases `1 ≤ c < n` coprime to `n` with order `6 * p ^ j` modulo `n`.
The theorem equates the multisets of digits `c ^ (d + 1) / n % c` and `c ^ (e + 1) / n % c`.

Pair each row `c` with `c ^ d % n + 1`. Prime-power valuations give the modular polynomial
identities for this pairing, and the two possible sixth-root residues give equality of
the paired digits.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 6.
-/

namespace MetaMathlibExt

@[expose] public section

private lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 = 0)
    (k : ℕ) : (1 + z) ^ k = 1 + (k : R) * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1 + (k : R) * z) * (1 + z) =
          1 + ((k : R) + 1) * z + (k : R) * z ^ 2 := by ring
      _ = 1 + ((k : R) + 1) * z := by rw [hz, mul_zero, add_zero]

private lemma sixth_pow_of_cyclotomic_sq_zero {R : Type*} [CommRing R] (x : R)
    (h : (x ^ 2 - x + 1) ^ 2 = 0) :
    x ^ 6 = 1 - 2 * (x ^ 2 - x + 1) * (x + 1) := by
  linear_combination (x + 1) ^ 2 * h

private lemma fourth_pow_of_cyclotomic_sq_zero {R : Type*} [CommRing R] (x : R)
    (h : (x ^ 2 - x + 1) ^ 2 = 0) :
    x ^ 4 = -x + (x ^ 2 - x + 1) * (2 * x - 1) := by
  linear_combination h

private lemma fifth_pow_of_cyclotomic_sq_zero {R : Type*} [CommRing R] (x : R)
    (h : (x ^ 2 - x + 1) ^ 2 = 0) :
    x ^ 5 = 1 - x + (x ^ 2 - x + 1) * (x - 3) := by
  linear_combination (x + 2) * h

private lemma pow_four_mod_six {R : Type*} [CommRing R] (x : R) (k : ℕ)
    (h : (x ^ 2 - x + 1) ^ 2 = 0) (hk : k % 6 = 4) :
    3 * x ^ k = -3 * x + ((k : R) - 1) * (x ^ 2 - x + 1) * (2 * x - 1) := by
  let q := k / 6
  have hkq : k = 6 * q + 4 := by
    have := Nat.mod_add_div k 6
    omega
  let z := -2 * (x ^ 2 - x + 1) * (x + 1)
  have hz : z ^ 2 = 0 := by
    change (-2 * (x ^ 2 - x + 1) * (x + 1)) ^ 2 = 0
    linear_combination 4 * (x + 1) ^ 2 * h
  have h6 : x ^ 6 = 1 + z := by
    rw [sixth_pow_of_cyclotomic_sq_zero x h]
    dsimp [z]
    ring
  rw [hkq, pow_add, pow_mul, h6, one_add_pow_of_sq_zero z hz q,
    fourth_pow_of_cyclotomic_sq_zero x h, Nat.cast_add, Nat.cast_mul]
  dsimp [z]
  linear_combination (-6 * (q : R) * (2 * x ^ 2 + x - 2)) * h

private lemma pow_five_mod_six {R : Type*} [CommRing R] (x : R) (k : ℕ)
    (h : (x ^ 2 - x + 1) ^ 2 = 0) (hk : k % 6 = 5) :
    3 * x ^ k = 3 * (1 - x) + (x ^ 2 - x + 1) *
      (((k : R) - 2) * x - (2 * (k : R) - 1)) := by
  let q := k / 6
  have hkq : k = 6 * q + 5 := by
    have := Nat.mod_add_div k 6
    omega
  let z := -2 * (x ^ 2 - x + 1) * (x + 1)
  have hz : z ^ 2 = 0 := by
    change (-2 * (x ^ 2 - x + 1) * (x + 1)) ^ 2 = 0
    linear_combination 4 * (x + 1) ^ 2 * h
  have h6 : x ^ 6 = 1 + z := by
    rw [sixth_pow_of_cyclotomic_sq_zero x h]
    dsimp [z]
    ring
  rw [hkq, pow_add, pow_mul, h6, one_add_pow_of_sq_zero z hz q,
    fifth_pow_of_cyclotomic_sq_zero x h, Nat.cast_add, Nat.cast_mul]
  dsimp [z]
  linear_combination (-6 * (q : R) * (x ^ 2 - 2 * x - 4)) * h

private lemma cyclotomic_annihilator (p i j c : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hj : 0 < j) (hij : 2 * j ≤ i) (hc : 1 ≤ c)
    (horder : orderOf (c : ZMod (p ^ i)) = 6 * p ^ j) :
    (p ^ j : ZMod (p ^ i)) * ((c : ZMod (p ^ i)) ^ 2 - c + 1) = 0 ∧
    ((c : ZMod (p ^ i)) ^ 2 - c + 1) ^ 2 = 0 ∧
    (c : ZMod (p ^ j)) ^ 2 - c + 1 = 0 := by
  have hval := MetaMathlibExt.padicValNat_sq_sub_add_one_of_orderOf_eq p i j c hp hp6 hj hij horder
  rw [Nat.padicValNat_def] at hval
  have hdiv : p ^ (i - j) ∣ c ^ 2 - c + 1 := by
    rw [← hval]
    exact pow_multiplicity_dvd p _
  have hdQ : p ^ j ∣ c ^ 2 - c + 1 :=
    dvd_trans (Nat.pow_dvd_pow p (by omega)) hdiv
  obtain ⟨t, ht⟩ := hdiv
  have hcc : c ≤ c ^ 2 := by simpa [pow_two] using Nat.le_mul_of_pos_left c hc
  have hcast : (c : ZMod (p ^ i)) ^ 2 - c + 1 = (p : ZMod (p ^ i)) ^ (i - j) * t := by
    have h := congrArg (fun k : ℕ => (k : ZMod (p ^ i))) ht
    simpa only [Nat.cast_add, Nat.cast_sub hcc, Nat.cast_pow, Nat.cast_one, Nat.cast_mul] using h
  have hi : j + (i - j) = i := by omega
  have hn : (p : ZMod (p ^ i)) ^ i = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast, ← mul_assoc, ← pow_add, hi, hn, zero_mul]
  · rw [hcast, mul_pow, ← pow_mul]
    have he : (i - j) * 2 = i + (i - 2 * j) := by omega
    rw [he, pow_add, hn, zero_mul, zero_mul]
  · simpa only [Nat.cast_add, Nat.cast_sub hcc, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hdQ

private lemma annihilator_modEq {R : Type*} [CommRing R] (z : R) (Q a b : ℕ)
    (hz : (Q : R) * z = 0) (hab : a ≡ b [MOD Q]) : z * ((a : R) - b) = 0 := by
  have ha := congrArg (fun k : ℕ => (k : R)) (Nat.mod_add_div a Q)
  have hb := congrArg (fun k : ℕ => (k : R)) (Nat.mod_add_div b Q)
  have hh : (a : R) - b = (Q : R) * ((a / Q : ℕ) - (b / Q : ℕ) : R) := by
    simp only [Nat.cast_add, Nat.cast_mul] at ha hb
    rw [hab] at ha
    linear_combination hb - ha
  rw [hh]
  calc
    z * ((Q : R) * ((a / Q : ℕ) - (b / Q : ℕ) : R)) =
        ((Q : R) * z) * ((a / Q : ℕ) - (b / Q : ℕ) : R) := by ring
    _ = 0 := by rw [hz, zero_mul]

private lemma pow_succ_eq_pow {R : Type*} [CommRing R] (c d m Q : ℕ)
    (h3 : IsUnit (3 : R)) (hsq : ((c : R) ^ 2 - c + 1) ^ 2 = 0)
    (hQ : (Q : R) * ((c : R) ^ 2 - c + 1) = 0)
    (hd : d % 6 = 4) (hm : m % 6 = 5) (hmc : m * c ≡ d [MOD Q]) :
    (c : R) ^ d + 1 = (c : R) ^ m := by
  have hmd : ((c : R) ^ 2 - c + 1) * ((m : R) * c - d) = 0 := by
    simpa only [Nat.cast_mul] using annihilator_modEq _ Q (m * c) d hQ hmc
  apply h3.mul_left_cancel
  have h4 := pow_four_mod_six (c : R) d hsq hd
  have h5 := pow_five_mod_six (c : R) m hsq hm
  linear_combination h4 - h5 - (2 * (c : R) - 1) * hmd + 2 * (m : R) * hsq

private lemma cyclotomic_of_power_add_one {R : Type*} [CommRing R] (x : R) (d : ℕ)
    (h3 : IsUnit (3 : R)) (hsq : (x ^ 2 - x + 1) ^ 2 = 0) (hd : d % 6 = 4) :
    (x ^ d + 1) ^ 2 - (x ^ d + 1) + 1 = (d : R) * (x ^ 2 - x + 1) := by
  let y := x ^ d + 1
  have hy : 3 * y = 3 - 3 * x + ((d : R) - 1) * (x ^ 2 - x + 1) * (2 * x - 1) := by
    dsimp [y]
    linear_combination pow_four_mod_six x d hsq hd
  apply (h3.mul h3).mul_left_cancel
  change (3 * 3) * (y ^ 2 - y + 1) = (3 * 3) * ((d : R) * (x ^ 2 - x + 1))
  calc
    (3 * 3) * (y ^ 2 - y + 1) = (3 * y) ^ 2 - 3 * (3 * y) + 9 := by ring
    _ = (3 * 3) * ((d : R) * (x ^ 2 - x + 1)) := by
      rw [hy]
      linear_combination (((d : R) - 1) ^ 2 * (2 * x - 1) ^ 2 -
        12 * ((d : R) - 1)) * hsq

private lemma power_add_one_inverse {R : Type*} [CommRing R] (c d e Q : ℕ)
    (h3 : IsUnit (3 : R)) (hsq : ((c : R) ^ 2 - c + 1) ^ 2 = 0)
    (hQ : (Q : R) * ((c : R) ^ 2 - c + 1) = 0)
    (hd : d % 6 = 4) (he : e % 6 = 4) (hde : d * e ≡ 1 [MOD Q]) :
    ((c : R) ^ d + 1) ^ e + 1 = c := by
  let x := (c : R)
  let y := x ^ d + 1
  let z := x ^ 2 - x + 1
  have hy : 3 * y = 3 - 3 * x + ((d : R) - 1) * z * (2 * x - 1) := by
    dsimp [y, z]
    linear_combination pow_four_mod_six x d hsq hd
  have hcy : y ^ 2 - y + 1 = (d : R) * z := cyclotomic_of_power_add_one x d h3 hsq hd
  have hsy : (y ^ 2 - y + 1) ^ 2 = 0 := by
    rw [hcy, mul_pow, hsq, mul_zero]
  have hey := pow_four_mod_six y e hsy he
  rw [hcy] at hey
  have hde' : z * ((d : R) * e - 1) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using annihilator_modEq z Q (d * e) 1 hQ hde
  apply (h3.mul h3).mul_left_cancel
  change (3 * 3) * (y ^ e + 1) = (3 * 3) * x
  linear_combination 3 * hey + (-3 + 2 * (d : R) * ((e : R) - 1) * z) * hy -
    3 * (2 * x - 1) * hde' +
    2 * (d : R) * ((e : R) - 1) * ((d : R) - 1) * (2 * x - 1) * hsq

private lemma cyclotomic_roots {R : Type*} [CommRing R] [IsLocalRing R] (b c : R)
    (h3 : IsUnit (3 : R)) (hb : b ^ 2 - b + 1 = 0) (hc : c ^ 2 - c + 1 = 0) :
    c = b ∨ c = 1 - b := by
  have hs : (1 - 2 * b) * (1 - 2 * b) = -3 := by linear_combination 4 * hb
  have hu : IsUnit (1 - 2 * b) := isUnit_of_mul_isUnit_left (hs.symm ▸ h3.neg)
  have ha : IsUnit ((c - b) + (1 - c - b)) := by
    convert hu using 1
    ring
  have hm : (c - b) * (1 - c - b) = 0 := by linear_combination hb - hc
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add ha with h | h
  · right
    have hz : 1 - c - b = 0 := h.mul_left_cancel (hm.trans (mul_zero _).symm)
    linear_combination -hz
  · left
    have hz : c - b = 0 := h.mul_left_cancel (by simpa only [mul_comm, zero_mul] using hm)
    linear_combination hz

private lemma product_of_power_add_one {R : Type*} [CommRing R] (c d Q : ℕ)
    (h3 : IsUnit (3 : R)) (hsq : ((c : R) ^ 2 - c + 1) ^ 2 = 0)
    (hQ : (Q : R) * ((c : R) ^ 2 - c + 1) = 0) (hd : d % 6 = 4)
    (hcase : d ≡ c ^ 4 [MOD Q] ∨ d ≡ c ^ 2 [MOD Q]) :
    (c : R) * ((c : R) ^ d + 1) = 1 ∨
      (c : R) * ((c : R) ^ d + 1) = c + ((c : R) ^ d + 1) := by
  let x := (c : R)
  let z := x ^ 2 - x + 1
  have h4 := pow_four_mod_six x d hsq hd
  rcases hcase with hc | hc
  · left
    have hz : z * ((d : R) - x ^ 4) = 0 := by
      simpa only [Nat.cast_pow] using annihilator_modEq z Q d (c ^ 4) hQ hc
    have hdx : z * ((d : R) + x) = 0 := by
      rw [fourth_pow_of_cyclotomic_sq_zero x hsq] at hz
      linear_combination hz + (2 * x - 1) * hsq
    apply h3.mul_left_cancel
    linear_combination x * h4 + (x - 2) * hdx + (2 * (d : R) - 3) * hsq
  · right
    have hz : z * ((d : R) - x ^ 2) = 0 := by
      simpa only [Nat.cast_pow] using annihilator_modEq z Q d (c ^ 2) hQ hc
    have hdx : z * ((d : R) - x + 1) = 0 := by linear_combination hz + hsq
    apply h3.mul_left_cancel
    linear_combination (x - 1) * h4 - (x + 1) * hdx + (2 * (d : R) - 3) * hsq

private lemma paired_divisions (a b n : ℕ) (ha : 1 < a) (hb : 1 < b)
    (han : a < n) (hbn : b < n) (h : a * b ≡ 1 [MOD n] ∨ a * b ≡ a + b [MOD n]) :
    a * (b - 1) / n = b * (a - 1) / n := by
  have hn : 0 < n := by omega
  have hu : a * (b - 1) + a = a * b := by
    calc
      a * (b - 1) + a = a * (b - 1 + 1) := by ring
      _ = a * b := by rw [Nat.sub_add_cancel (by omega)]
  have hv : b * (a - 1) + b = a * b := by
    calc
      b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = a * b := by rw [Nat.sub_add_cancel (by omega), mul_comm]
  rcases h with h | h
  · have hr : a * b % n = 1 := by
      calc
        a * b % n = 1 % n := h
        _ = 1 := Nat.mod_eq_of_lt (by omega)
    have hab := Nat.mod_add_div (a * b) n
    rw [hr] at hab
    have hu' : a * (b - 1) + n = n + 1 - a + n * (a * b / n) := by omega
    have hv' : b * (a - 1) + n = n + 1 - b + n * (a * b / n) := by omega
    have hu'' := congrArg (fun k : ℕ => k / n) hu'
    have hv'' := congrArg (fun k : ℕ => k / n) hv'
    rw [Nat.add_div_right _ hn, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt (show n + 1 - a < n by omega)] at hu''
    rw [Nat.add_div_right _ hn, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt (show n + 1 - b < n by omega)] at hv''
    omega
  · have hab := Nat.mod_add_div (a * b) n
    have hs := Nat.mod_add_div (a + b) n
    rw [h] at hab
    have hu' : a * (b - 1) + n * ((a + b) / n) = b + n * (a * b / n) := by omega
    have hv' : b * (a - 1) + n * ((a + b) / n) = a + n * (a * b / n) := by omega
    have hu'' := congrArg (fun k : ℕ => k / n) hu'
    have hv'' := congrArg (fun k : ℕ => k / n) hv'
    rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hbn] at hu''
    rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt han] at hv''
    omega

private lemma row_power_add_one (p i j c d e : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hj : 0 < j) (hij : 2 * j ≤ i) (hc : 1 < c) (hcn : c < p ^ i)
    (hcop : Nat.Coprime c (p ^ i)) (horder : orderOf (c : ZMod (p ^ i)) = 6 * p ^ j)
    (h3 : IsUnit (3 : ZMod (p ^ i))) (h6Q : Nat.Coprime 6 (p ^ j))
    (hd : d % 6 = 4) (he : e % 6 = 4) (hdcop : Nat.Coprime d (p ^ j))
    (hde : d * e ≡ 1 [MOD p ^ j]) :
    let y := c ^ d % (p ^ i) + 1
    1 < y ∧ y < p ^ i ∧ Nat.Coprime y (p ^ i) ∧
      orderOf (y : ZMod (p ^ i)) = 6 * p ^ j ∧ y ^ e % (p ^ i) + 1 = c := by
  intro y
  let n := p ^ i
  let Q := p ^ j
  have hn : 1 < n := by omega
  have : Fact (1 < n) := ⟨hn⟩
  obtain ⟨hQ, hsq, _⟩ := cyclotomic_annihilator p i j c hp hp6 hj hij (by omega) horder
  replace hQ : (Q : ZMod n) * ((c : ZMod n) ^ 2 - c + 1) = 0 := by
    simpa only [Q, Nat.cast_pow] using hQ
  have hperiod : c ^ 6 ≡ 1 [MOD Q] := by
    simpa only [pow_zero] using MetaMathlibExt.pow_modEq_pow_of_modEq_six p i j c 6 0
      hp hj hij horder (by decide)
  have hcc : Nat.Coprime c Q := Nat.coprime_of_mul_modEq_one (c ^ 5) (by
    simpa only [← pow_succ', Nat.add_comm] using hperiod)
  obtain ⟨m, hm6, hmQ⟩ := Nat.chineseRemainder h6Q 5 (d * c ^ 5)
  have hm6' : m % 6 = 5 := by simpa [Nat.ModEq] using hm6
  have hmc : m * c ≡ d [MOD Q] := by
    have h : (d * c ^ 5) * c ≡ d [MOD Q] := by
      simpa only [mul_assoc, ← pow_succ, mul_one] using hperiod.mul_left d
    exact (hmQ.mul_right c).trans h
  have hmC6 : Nat.Coprime m 6 := by
    change m.gcd 6 = 1
    rw [hm6.gcd_eq]
    decide
  have hmCQ : Nat.Coprime m Q := by
    change m.gcd Q = 1
    rw [hmQ.gcd_eq]
    exact hdcop.mul_left (hcc.pow_left 5)
  have hmCL : Nat.Coprime m (6 * Q) := hmC6.mul_right hmCQ
  have hycast : (y : ZMod n) = (c : ZMod n) ^ d + 1 := by
    simp only [y, n, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod, Nat.cast_pow]
  have hypow : (y : ZMod n) = (c : ZMod n) ^ m :=
    hycast.trans (pow_succ_eq_pow c d m Q h3 hsq hQ hd hm6' hmc)
  have hyorder : orderOf (y : ZMod n) = 6 * Q := by
    rw [hypow, Nat.Coprime.orderOf_pow]
    · exact horder
    · rw [horder]
      exact hmCL.symm
  have hycop : Nat.Coprime y n := (ZMod.isUnit_iff_coprime y n).mp
    (hypow.symm ▸ ((ZMod.isUnit_iff_coprime c n).mpr hcop).pow m)
  have hyn : y < n := by
    have hy_le : y ≤ n := by
      have := Nat.mod_lt (c ^ d) (by omega : 0 < n)
      change c ^ d % n + 1 ≤ n
      omega
    by_contra! h
    have hy_eq : y = n := by omega
    rw [hy_eq, Nat.coprime_self] at hycop
    omega
  have hypos : 1 < y := by
    have hyle : 1 ≤ y := Nat.succ_le_succ (Nat.zero_le _)
    by_contra! h
    have hy_eq : y = 1 := by omega
    rw [hy_eq] at hyorder
    simp only [Nat.cast_one, orderOf_one] at hyorder
    have := pow_pos hp.pos j
    dsimp [Q] at hyorder
    omega
  have hback : (y : ZMod n) ^ e + 1 = c := by
    rw [hycast]
    exact power_add_one_inverse c d e Q h3 hsq hQ hd he hde
  have hback' : y ^ e % n + 1 = c := by
    have hcast : ((y ^ e % n + 1 : ℕ) : ZMod n) = c := by
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_mod, Nat.cast_pow] using hback
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hcn] at hcast
    have hr : y ^ e % n < n := Nat.mod_lt _ (by omega)
    have hlt : y ^ e % n + 1 < n := by
      by_contra! h
      have heq : y ^ e % n + 1 = n := by omega
      rw [heq, Nat.mod_self] at hcast
      omega
    simpa only [Nat.mod_eq_of_lt hlt] using hcast
  exact ⟨hypos, hyn, hycop, hyorder, hback'⟩

/-- **Class C matched columns of repetend tables.** Let $p$ be a prime with $p \equiv 1 \pmod 6$,
let $j \ge 1$ and $i \ge 2j$, and put $n = p^i$, $Q = p^j$ and $L = 6Q$. Let $b$ be a natural
number of multiplicative order $L$ modulo $n$, and let $d, e < L$ be natural numbers with
$d \equiv b^2 \pmod Q$, $e \equiv b^4 \pmod Q$ and $d \equiv e \equiv 4 \pmod 6$. Let the rows be
the integers $c$ with $1 \le c < n$, $\gcd(c, n) = 1$ and multiplicative order $L$ modulo $n$, and
let column $s$ be the multiset of the digits $\lfloor c^{s+1}/n \rfloor \bmod c$ over these rows.
Then columns $d$ and $e$ are equal.

Theorem 6 of the source also says when the digit difference between these columns is $0$; that
clause is not stated here.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 6 (`integers-2025-A26-thm-6`). -/
public theorem repetend_columns_eq_of_crt_sq (p i j b d e : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hj : 0 < j)
    (hij : 2 * j ≤ i) (hb : orderOf (b : ZMod (p ^ i)) = 6 * p ^ j) (hdL : d < 6 * p ^ j)
    (heL : e < 6 * p ^ j) (hdQ : d ≡ b ^ 2 [MOD p ^ j]) (heQ : e ≡ b ^ 4 [MOD p ^ j])
    (hd6 : d ≡ 4 [MOD 6]) (he6 : e ≡ 4 [MOD 6]) :
    let n := p ^ i
    let B := (Finset.Ico 1 n).filter fun c => Nat.Coprime c n ∧ orderOf (c : ZMod n) = 6 * p ^ j
    (B.val.map fun c => c ^ (d + 1) / n % c) = B.val.map fun c => c ^ (e + 1) / n % c := by
  intro n B
  have hpgt : 6 < p := by
    have := hp.two_le
    omega
  have hi : 0 < i := by omega
  have hn : 1 < n := Nat.one_lt_pow hi.ne' hp.one_lt
  have : Fact (1 < n) := ⟨hn⟩
  have h3p : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega)).symm
  have hpC : Nat.Coprime p 6 := by
    change p.gcd 6 = 1
    exact (show p ≡ 1 [MOD 6] from hp6).gcd_eq.trans (by decide)
  have h6Q : Nat.Coprime 6 (p ^ j) := hpC.symm.pow_right j
  have h3 : IsUnit (3 : ZMod n) := (ZMod.isUnit_iff_coprime 3 n).mpr (h3p.pow_right i)
  have h3Q : IsUnit (3 : ZMod (p ^ j)) :=
    (ZMod.isUnit_iff_coprime 3 (p ^ j)).mpr (h3p.pow_right j)
  have hL : 1 < 6 * p ^ j := by
    have := pow_pos hp.pos j
    omega
  have hb1 : 1 ≤ b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    rw [hb0] at hb
    simp at hb
    omega
  have hperiod : b ^ 6 ≡ 1 [MOD p ^ j] := by
    simpa only [pow_zero] using pow_modEq_pow_of_modEq_six p i j b 6 0 hp hj hij hb (by decide)
  have hde : d * e ≡ 1 [MOD p ^ j] := by
    have h := hdQ.mul heQ
    rw [← pow_add] at h
    exact h.trans hperiod
  have hdcop : Nat.Coprime d (p ^ j) := Nat.coprime_of_mul_modEq_one e hde
  have hecop : Nat.Coprime e (p ^ j) := Nat.coprime_of_mul_modEq_one d (by rwa [mul_comm])
  have hd : d % 6 = 4 := by
    rw [← Nat.mod_eq_of_lt hdL, Nat.mod_mod_of_dvd _ (dvd_mul_right 6 (p ^ j))]
    exact hd6
  have he : e % 6 = 4 := by
    rw [← Nat.mod_eq_of_lt heL, Nat.mod_mod_of_dvd _ (dvd_mul_right 6 (p ^ j))]
    exact he6
  let f := fun c => c ^ d % n + 1
  let g := fun c => c ^ e % n + 1
  have rows (c : ℕ) (hc : c ∈ B) :
      1 < c ∧ c < n ∧ Nat.Coprime c n ∧ orderOf (c : ZMod n) = 6 * p ^ j := by
    obtain ⟨hcI, hcop, hord⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hcn⟩ := Finset.mem_Ico.mp hcI
    refine ⟨?_, hcn, hcop, hord⟩
    by_contra! h
    have hc_eq : c = 1 := by omega
    rw [hc_eq] at hord
    simp at hord
    omega
  have map_rows (c : ℕ) (hc : c ∈ B) : f c ∈ B ∧ g (f c) = c := by
    obtain ⟨hc1, hcn, hcop, hord⟩ := rows c hc
    obtain ⟨hy1, hyn, hycop, hyord, hback⟩ :=
      row_power_add_one p i j c d e hp hp6 hj hij hc1 hcn hcop hord h3 h6Q hd he hdcop hde
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_lt hy1, hyn⟩, hycop, hyord⟩, hback⟩
  have map_rows' (c : ℕ) (hc : c ∈ B) : g c ∈ B ∧ f (g c) = c := by
    obtain ⟨hc1, hcn, hcop, hord⟩ := rows c hc
    obtain ⟨hy1, hyn, hycop, hyord, hback⟩ :=
      row_power_add_one p i j c e d hp hp6 hj hij hc1 hcn hcop hord h3 h6Q he hd hecop
        (by rwa [mul_comm])
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_of_lt hy1, hyn⟩, hycop, hyord⟩, hback⟩
  have hinj : Set.InjOn f B := fun c hc c' hc' h => by
    rw [← (map_rows c hc).2, ← (map_rows c' hc').2]
    exact congrArg g h
  have himage : B.image f = B := by
    refine Finset.Subset.antisymm (fun c hc => ?_) (fun c hc => ?_)
    · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hc
      exact (map_rows b' hb').1
    · exact Finset.mem_image.mpr ⟨g c, (map_rows' c hc).1, (map_rows' c hc).2⟩
  conv_rhs => rw [← himage, Finset.image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun c hc => ?_
  replace hc : c ∈ B := Finset.mem_val.mp hc
  obtain ⟨hc1, hcn, hcop, hord⟩ := rows c hc
  obtain ⟨hy1, hyn, _, _, hback⟩ :=
    row_power_add_one p i j c d e hp hp6 hj hij hc1 hcn hcop hord h3 h6Q hd he hdcop hde
  obtain ⟨hQ, hsq, hcsmall⟩ := cyclotomic_annihilator p i j c hp hp6 hj hij (by omega) hord
  have hbsmall := (cyclotomic_annihilator p i j b hp hp6 hj hij hb1 hb).2.2
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero j := ⟨hj.ne'⟩
  have hcase : d ≡ c ^ 4 [MOD p ^ j] ∨ d ≡ c ^ 2 [MOD p ^ j] := by
    rcases cyclotomic_roots (b : ZMod (p ^ j)) (c : ZMod (p ^ j)) h3Q hbsmall hcsmall with h | h
    · right
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
      rw [h]
      simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hdQ
    · left
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, h]
      have hpow : (1 - (b : ZMod (p ^ j))) ^ 4 = (b : ZMod (p ^ j)) ^ 2 := by
        linear_combination ((b : ZMod (p ^ j)) ^ 2 - 3 * b + 1) * hbsmall
      rw [hpow, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hdQ
  replace hQ : ((p ^ j : ℕ) : ZMod n) * ((c : ZMod n) ^ 2 - c + 1) = 0 := by
    simpa only [Nat.cast_pow] using hQ
  have hprod := product_of_power_add_one c d (p ^ j) h3 hsq hQ hd hcase
  have hycast : (f c : ZMod n) = (c : ZMod n) ^ d + 1 := by
    simp only [f, Nat.cast_add, Nat.cast_one, ZMod.natCast_mod, Nat.cast_pow]
  have hprod' : c * f c ≡ 1 [MOD n] ∨ c * f c ≡ c + f c [MOD n] := by
    rw [← hycast] at hprod
    rcases hprod with h | h
    · left
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
      exact h
    · right
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h
  have hback' : (f c) ^ e % n = c - 1 := by
    change (f c) ^ e % n + 1 = c at hback
    omega
  simp only [Function.comp_apply]
  conv_lhs => rw [← Nat.mod_mul_left_div_self, pow_succ', Nat.mul_mod_mul_left]
  conv_rhs => rw [← Nat.mod_mul_left_div_self, pow_succ', Nat.mul_mod_mul_left, hback']
  change c * (f c - 1) / n = f c * (c - 1) / n
  exact paired_divisions c (f c) n hc1 hy1 hcn hyn hprod'

end

end MetaMathlibExt
