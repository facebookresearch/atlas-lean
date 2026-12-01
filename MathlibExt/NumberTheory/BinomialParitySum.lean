/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.NumberTheory.BinomialModTwoRunLength
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise

/-!
# Binomial parity sums

Lucas's theorem in base two lets us evaluate binomial parity sums by comparing the binary
digits of the binomial arguments. We evaluate a sum at one less than a power of two and
express three other sums as run length transforms. For the product involving $\binom{3k}{k}$,
the nonzero terms correspond to submasks with no adjacent set bits, counted by a two-state
recurrence. Each maximal run of $i$ ones contributes $F_{i+2}$.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, pp. 1–17, Theorem 3, p. 7,
  and Theorems 4–5 and Lemma 2.
* Chai Wah Wu, *Sums of Products of Binomial Coefficients Mod 2 and Run Length Transforms
  of Sequences*, INTEGERS 22 (2022), Article A81, pp. 1–16, Section 4.2, Theorem 7, p. 8.
-/

namespace MetaMathlibExt

namespace sum_choose_two_pow_mul_mod_two_two_pow_sub_one

private theorem choose_mod_two_eq_one_iff (n k : ℕ) :
    n.choose k % 2 = 1 ↔ ∀ i, k.testBit i → n.testBit i := by
  let bound := max n k
  have hn : n < 2 ^ bound := (le_max_left n k).trans_lt Nat.lt_two_pow_self
  have hk : k < 2 ^ bound := (le_max_right n k).trans_lt Nat.lt_two_pow_self
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have digit (i : ℕ) :
      (n / 2 ^ i % 2).choose (k / 2 ^ i % 2) =
        if k.testBit i → n.testBit i then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with hn' | hn' <;>
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with hk' | hk' <;>
      simp [hn', hk']
  have lucas := Choose.choose_modEq_prod_range_choose_nat hn hk
  change n.choose k % 2 = _ % 2 at lucas
  rw [lucas]
  simp_rw [digit]
  constructor
  · intro h i hi
    by_cases hil : i < bound
    · by_contra hn'
      have hz : (∏ j ∈ Finset.range bound, if k.testBit j → n.testBit j then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hil) (ite_eq_right (fun h' => hn' (h' hi)))
      simp [hz] at h
    · have : k < 2 ^ i := hk.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hil))
      simp [Nat.testBit_lt_two_pow this] at hi
  · intro h
    rw [Finset.prod_eq_one fun i _ => ite_eq_left (h i)]
    decide

private theorem add_eq_shift_of_choose_mod_two_eq_one {m ℓ k : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hk : k < 2 ^ ℓ) (h : (2 ^ m * k).choose (2 ^ ℓ - 1 + k) % 2 = 1) :
    2 ^ ℓ - 1 + k = 2 ^ m * k := by
  have hbits := (choose_mod_two_eq_one_iff _ _).mp h
  have hshift : (2 ^ m * k).testBit 0 = false := by
    rw [mul_comm, Nat.testBit_mul_two_pow]
    simp [hm.not_ge]
  have hmask : (2 ^ ℓ - 1) % 2 = 1 := by
    apply of_decide_eq_true
    rw [← Nat.testBit_zero, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hℓ
  have hsum : ¬ (2 ^ ℓ - 1 + k).testBit 0 := by
    intro hb
    have := hbits 0 hb
    simp [hshift] at this
  have hodd : k = 2 * (k / 2) + 1 := by
    simp only [Nat.testBit_zero, decide_eq_true_eq] at hsum
    omega
  have hpos : 0 < (2 : ℕ) ^ ℓ := by positivity
  have hsmall : 2 * (k / 2) < 2 ^ ℓ := by omega
  have hsplit : 2 ^ ℓ - 1 + k = 2 ^ ℓ ||| 2 * (k / 2) := by
    calc
      2 ^ ℓ - 1 + k = 2 ^ ℓ + 2 * (k / 2) := by omega
      _ = _ := by simpa only [mul_one] using Nat.two_pow_add_eq_or_of_lt hsmall 1
  -- The bottom replaces bit zero of `k` with bit `ℓ`. The top shifts every set bit of `k`.
  have hbottom : (2 ^ ℓ - 1 + k).bitIndices.toFinset =
      insert ℓ (2 * (k / 2)).bitIndices.toFinset := by
    ext i
    simp only [hsplit, Finset.mem_insert, List.mem_toFinset, Nat.mem_bitIndices,
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := i)]
  have hnew : ℓ ∉ (2 * (k / 2)).bitIndices.toFinset := by
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_lt_two_pow hsmall,
      Bool.false_eq_true, not_false_eq_true]
  have hcardBottom : (2 ^ ℓ - 1 + k).bitIndices.toFinset.card = k.bitIndices.length := by
    rw [hbottom, Finset.card_insert_of_notMem hnew,
      List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    conv_rhs => rw [hodd]
    simp
  have hcardTop : (2 ^ m * k).bitIndices.toFinset.card = k.bitIndices.length := by
    rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, Nat.bitIndices_two_pow_mul,
      List.length_map]
  have heq := Finset.eq_of_subset_of_card_le
    (s := (2 ^ ℓ - 1 + k).bitIndices.toFinset) (t := (2 ^ m * k).bitIndices.toFinset)
    (by simpa only [Finset.subset_iff, List.mem_toFinset, Nat.mem_bitIndices] using hbits)
    (hcardTop.trans hcardBottom.symm).le
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simpa only [List.mem_toFinset, Nat.mem_bitIndices] using Finset.ext_iff.mp heq i

end sum_choose_two_pow_mul_mod_two_two_pow_sub_one

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
/-- **Binomial parity sums at one less than a power of two.** For all natural numbers $m$ and
$\ell$, with $n = 2^\ell - 1$, the sum
$$\sum_{k=0}^{n} \left( \binom{2^m k}{n + k} \binom{n}{k} \bmod 2 \right)$$
equals $1$ if $m$ divides $\ell$, and $0$ otherwise.

The paper takes $m \ge 2$; the statement holds for every $m$, where $0$ divides $\ell$ only
when $\ell = 0$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Lemma 2. -/
public theorem sum_choose_two_pow_mul_mod_two_two_pow_sub_one (m ℓ : ℕ) :
    ∑ k ∈ Finset.range (2 ^ ℓ - 1 + 1), ((2 ^ m * k).choose (2 ^ ℓ - 1 + k) * (2 ^ ℓ -
        1).choose k) % 2 =
      if m ∣ ℓ then 1 else 0 := by
  by_cases hℓ : ℓ = 0
  · subst ℓ
    simp
  have hℓ' : 0 < ℓ := Nat.pos_of_ne_zero hℓ
  have hn : 0 < 2 ^ ℓ - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hℓ (by decide))
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, one_mul, Nat.zero_dvd, ite_eq_right hℓ]
    apply Finset.sum_eq_zero
    intro k _
    rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 ^ ℓ - 1 + k), zero_mul, Nat.zero_mod]
  let n := (2 : ℕ) ^ ℓ - 1
  let q := (2 : ℕ) ^ m
  change (∑ k ∈ Finset.range (n + 1), ((q * k).choose (n + k) * n.choose k) % 2) = _
  have hq : 0 < q - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hm (by decide))
  have hdiv : q - 1 ∣ n ↔ m ∣ ℓ := by
    change 2 ^ m - 1 ∣ 2 ^ ℓ - 1 ↔ m ∣ ℓ
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.sub_eq_zero_iff_le]
    constructor
    · intro h
      by_contra hne
      exact (Nat.one_lt_pow hne (by decide)).not_ge h
    · intro h
      simp [h]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ((q * k).choose (n + k) * n.choose k) % 2 = 1 ↔ (q - 1) * k = n := by
    have hk' : k < 2 ^ ℓ := by
      have hp : 1 ≤ (2 : ℕ) ^ ℓ := Nat.succ_le_of_lt (by positivity)
      simpa only [n, Nat.sub_add_cancel hp] using Finset.mem_range.mp hk
    have hchoose : n.choose k % 2 = 1 := by
      apply (choose_mod_two_eq_one_iff n k).mpr
      intro i hi
      change (2 ^ ℓ - 1).testBit i = true
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      by_contra! hle
      have hlt := hk'.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle)
      simp [Nat.testBit_lt_two_pow hlt] at hi
    have hle : k ≤ q * k := Nat.le_mul_of_pos_left k (by dsimp [q]; positivity)
    rw [Nat.mul_mod, hchoose, mul_one, Nat.mod_mod, Nat.sub_mul, one_mul, Nat.sub_eq_iff_eq_add hle]
    refine ⟨fun h => (add_eq_shift_of_choose_mod_two_eq_one (Nat.pos_of_ne_zero hm) hℓ' hk' h).symm,
      fun h => ?_⟩
    rw [h, Nat.choose_self]
  by_cases h : m ∣ ℓ
  · obtain ⟨a, ha⟩ := hdiv.mpr h
    have ha' : a ∈ Finset.range (n + 1) := Finset.mem_range.mpr
      ((Nat.le_mul_of_pos_left a hq).trans_lt (ha ▸ Nat.lt_succ_self n))
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem a ha']
    · exact (hterm a ha').mpr ha.symm
    · intro k hk hne
      exact (Nat.mod_two_eq_zero_or_one _).resolve_right fun h₁ =>
        hne (Nat.eq_of_mul_eq_mul_left hq ((hterm k hk).mp h₁ |>.trans ha))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k hk
    exact (Nat.mod_two_eq_zero_or_one _).resolve_right fun h₁ =>
      h (hdiv.mp ⟨k, ((hterm k hk).mp h₁).symm⟩)

-- The mask after adding a low bit gains a low bit exactly when the two low bits are both 1.
private theorem adjacentMask_bit (b : Bool) (n : ℕ) :
    Nat.bit b n &&& (Nat.bit b n >>> 1) = Nat.bit (b && n.testBit 0) (n &&& (n >>> 1)) := by
  rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.bit_div_two, ← Nat.land_bit,
    Nat.bit_testBit_zero_shiftRight_one]

-- The exponent counts pairs in the digits of `n`, in the `c` preceding ones, and at their join.
private theorem bitRunLengths_prod_pow_two (n c : ℕ) :
    ((bitRunLengths (Nat.digits 2 n) c).map (fun i => (2 : ℤ) ^ (i - 1))).prod =
      2 ^ ((n &&& (n >>> 1)).bitIndices.length +
        if c = 0 then 0 else c - 1 + (n.testBit 0).toNat) := by
  induction n using Nat.binaryRecFromOne generalizing c with
  | zero => by_cases hc : c = 0 <;> simp [bitRunLengths, hc]
  | one =>
    have hd : Nat.digits 2 1 = [1] := by decide
    rw [hd]
    by_cases hc : c = 0 <;> simp [bitRunLengths, hc]
    omega
  | bit b n hn ih =>
    have hbit : Nat.bit b n ≠ 0 := fun h => hn (Nat.bit_eq_zero_iff.mp h).1
    rw [Nat.digits_eq_cons_digits_div (by decide) hbit, Nat.bit_mod_two, Nat.bit_div_two,
      adjacentMask_bit, Nat.testBit_bit_zero]
    cases b
    · rw [Bool.false_and, Nat.bitIndices_bit_false]
      by_cases hc : c = 0 <;> simp [bitRunLengths, hc, ih, ← pow_add, add_comm]
    · rw [Bool.true_and]
      cases h : n.testBit 0 <;>
        simp only [Nat.bitIndices_bit_false, Nat.bitIndices_bit_true,
          List.length_cons, List.length_map] <;>
        by_cases hc : c = 0 <;> simp [bitRunLengths, ih, h, hc] <;> omega

private theorem mul_mod_two_eq_one_iff (a b : ℕ) :
    a * b % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]

-- If the odd terms are exactly the submasks of `mask`, they are in bijection with its powerset.
private theorem sum_mod_two_eq_pow_bitIndices_length (f : ℕ → ℕ) {n mask : ℕ}
    (hmask : mask ≤ n) (hf : ∀ k, f k % 2 = 1 ↔ ∀ i, k.testBit i → mask.testBit i) :
    (∑ k ∈ Finset.range (n + 1), f k % 2) = 2 ^ mask.bitIndices.length := by
  classical
  calc
    _ = ((Finset.range (n + 1)).filter (fun k => f k % 2 = 1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rcases Nat.mod_two_eq_zero_or_one (f k) with h | h <;> simp [h]
    _ = (Finset.equivBitIndices mask).powerset.card := by
      apply Finset.card_equiv Finset.equivBitIndices
      intro k
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_powerset,
        Finset.equivBitIndices_apply, Finset.subset_iff, List.mem_toFinset, Nat.mem_bitIndices, hf]
      exact and_iff_right_of_imp fun h => (Nat.le_of_testBit h).trans hmask
    _ = _ := by
      rw [Finset.card_powerset, Finset.equivBitIndices_apply,
        List.toFinset_card_of_nodup Nat.bitIndices_nodup]

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem sum_choose_two_mul_mod_two_eq_pow (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) * n.choose k) % 2) =
      2 ^ (n &&& (n >>> 1)).bitIndices.length := by
  apply sum_mod_two_eq_pow_bitIndices_length
  · exact Nat.le_of_testBit fun i hi =>
      (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using hi)).1
  · intro k
    simp only [mul_mod_two_eq_one_iff, choose_mod_two_eq_one_iff, ← Nat.bit_false_apply,
      Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, Nat.add_comm 1]
    constructor
    · rintro ⟨hshift, h⟩ i hi
      exact ⟨h i hi, hshift (i + 1) (by simpa only [Nat.testBit_bit_succ] using hi)⟩
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => (h i hi).1⟩
      cases i with
      | zero => simp only [Nat.testBit_bit_zero, Bool.false_eq_true] at hi
      | succ i => exact (h i (by simpa only [Nat.testBit_bit_succ] using hi)).2

/-- **Rampersad–Wiebe Theorem 4.** Let $T$ be the run length transform of the sequence $S$ with
$S(0) = 1$ and $S(i) = 2^{i-1}$ for $i \ge 1$, i.e. of $1, 1, 2, 4, 8, \dots$. Then for every
natural number $n$, $\sum_{k=0}^{n} \left(\binom{n}{2k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 4. -/
public theorem runLengthTransform_choose_two_mul_pow_two (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i = 0 then 1 else 2 ^ (i - 1)) n := by
  rw [sum_choose_two_mul_mod_two_eq_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hseq : (fun i : ℕ => if i = 0 then (1 : ℤ) else 2 ^ (i - 1)) =
      fun i => 2 ^ (i - 1) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [hseq, runLengthTransform, binaryRunLengths, bitRunLengths_prod_pow_two]
  simp

private theorem forall_testBit_bit {b : Bool} {n : ℕ} {P : ℕ → Prop} :
    (∀ i, (Nat.bit b n).testBit i → P i) ↔ (b → P 0) ∧ ∀ i, n.testBit i → P (i + 1) := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.testBit_bit_zero] using h 0,
      fun i => by simpa only [Nat.testBit_bit_succ] using h (i + 1)⟩
  · rintro ⟨h₀, hs⟩ (i | i)
    · simpa only [Nat.testBit_bit_zero] using h₀
    · simpa only [Nat.testBit_bit_succ] using hs i

-- Two low ones force a carry and erase a required bit of `b`; otherwise strip the low bits.
open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem choose_add_mod_two_eq_one_iff (a b : ℕ) :
    (a + b).choose b % 2 = 1 ↔ ∀ i, b.testBit i → a.testBit i = false := by
  rw [choose_mod_two_eq_one_iff]
  induction b using Nat.binaryRec generalizing a with
  | zero => simp
  | bit d b ih =>
    cases a using Nat.bitCasesOn with
    | bit c a =>
      cases c
      · rw [← Nat.bit_add]
        simp only [forall_testBit_bit, Nat.testBit_bit_zero, Nat.testBit_bit_succ]
        simpa using ih a
      · cases d
        · rw [← Nat.bit_add']
          simp only [forall_testBit_bit, Nat.testBit_bit_zero, Nat.testBit_bit_succ]
          simpa using ih a
        · have hc : Nat.bit true a + Nat.bit true b = Nat.bit false (a + b + 1) := by
            simp only [Nat.bit_val, Bool.toNat_true, Bool.toNat_false]
            omega
          rw [hc]
          simp only [forall_testBit_bit, Nat.testBit_bit_zero]
          simp

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem sum_choose_add_two_mul_mod_two_eq_pow (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((n + 2 * k).choose (2 * k) * n.choose k) % 2) =
      2 ^ (Nat.ldiff n (n >>> 1)).bitIndices.length := by
  -- These are precisely the most significant positions of the runs of ones.
  have hbit (i : ℕ) : (Nat.ldiff n (n >>> 1)).testBit i ↔
      n.testBit i ∧ n.testBit (i + 1) = false := by
    simp [Nat.testBit_ldiff, Nat.testBit_shiftRight, Nat.add_comm]
  apply sum_mod_two_eq_pow_bitIndices_length
  · exact Nat.le_of_testBit fun i hi => ((hbit i).mp hi).1
  · intro k
    rw [mul_mod_two_eq_one_iff, choose_add_mod_two_eq_one_iff, choose_mod_two_eq_one_iff,
      ← Nat.bit_false_apply]
    simp only [forall_testBit_bit, Bool.false_eq_true, false_implies, true_and, hbit]
    exact ⟨fun ⟨hshift, h⟩ i hi => ⟨h i hi, hshift i hi⟩, fun h =>
      ⟨fun i hi => (h i hi).2, fun i hi => (h i hi).1⟩⟩

private theorem runEndMask_bit (b : Bool) (n : ℕ) :
    Nat.ldiff (Nat.bit b n) (Nat.bit b n >>> 1) =
      Nat.bit (b && !(n.testBit 0)) (Nat.ldiff n (n >>> 1)) := by
  rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.bit_div_two, ← Nat.ldiff_bit,
    Nat.bit_testBit_zero_shiftRight_one]

-- The accumulated `c` ones start an additional run exactly when the remaining digits begin
-- with zero or are empty. Otherwise they extend a run that the mask already counts.
private theorem bitRunLengths_prod_one_two (n c : ℕ) :
    ((bitRunLengths (Nat.digits 2 n) c).map (fun i => if i = 0 then 1 else (2 : ℤ))).prod =
      2 ^ ((Nat.ldiff n (n >>> 1)).bitIndices.length +
        if c ≠ 0 ∧ n.testBit 0 = false then 1 else 0) := by
  have hzero (m : ℕ) : Nat.ldiff m 0 = m := by
    apply Nat.eq_of_testBit_eq
    simp [Nat.testBit_ldiff]
  induction n using Nat.binaryRecFromOne generalizing c with
  | zero => by_cases hc : c = 0 <;> simp [bitRunLengths, hzero, hc]
  | one => simp [bitRunLengths, hzero]
  | bit b n hn ih =>
    have hb : Nat.bit b n ≠ 0 := fun h => hn (Nat.bit_eq_zero_iff.mp h).1
    rw [Nat.digits_eq_cons_digits_div (by decide) hb, Nat.bit_mod_two, Nat.bit_div_two,
      runEndMask_bit, Nat.testBit_bit_zero]
    cases b
    · by_cases hc : c = 0 <;> simp [bitRunLengths, ih, hc, pow_succ']
    · cases h : n.testBit 0 <;> simp [bitRunLengths, ih, h]

/-- **Sum of $\binom{n+2k}{2k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+2k}{2k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the sequence $S$ with $S(0) = 1$ and
$S(i) = 2$ for $i \ge 1$, that is, $1, 2, 2, 2, \dots$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 5. -/
public theorem runLengthTransform_choose_add_two_mul_one_two (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 2 * k).choose (2 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i = 0 then 1 else 2) n := by
  rw [sum_choose_add_two_mul_mod_two_eq_pow, Nat.cast_pow, Nat.cast_ofNat,
    runLengthTransform, binaryRunLengths, bitRunLengths_prod_one_two]
  simp

open scoped Classical in
-- Weight of a submask with no adjacent ones, after a selected or unselected lower bit.
private noncomputable def independentWeight (n k : ℕ) (prev : Bool) : ℤ :=
  if (∀ i, k.testBit i → n.testBit i) ∧
      (∀ i, k.testBit i → k.testBit (i + 1) = false) ∧
      (prev → k.testBit 0 = false) then 1 else 0

open sum_choose_two_pow_mul_mod_two_two_pow_sub_one in
private theorem cast_choose_three_term (n k : ℕ) :
    ((((3 * k).choose k * n.choose k) % 2 : ℕ) : ℤ) = independentWeight n k false := by
  classical
  have h : (3 * k).choose k % 2 = 1 ↔
      ∀ i, k.testBit i → k.testBit (i + 1) = false := by
    rw [show 3 * k = 2 * k + k by omega, choose_add_mod_two_eq_one_iff, ← Nat.bit_false_apply]
    constructor
    · intro h i hi
      cases hnext : k.testBit (i + 1)
      · rfl
      · have hbad := h (i + 1) hnext
        simp only [Nat.testBit_bit_succ, hi, Bool.true_eq_false] at hbad
    · intro h i hi
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.testBit_bit_succ]
        cases hprev : k.testBit i
        · rfl
        · simpa only [hi] using h i hprev
  have hpar := mul_mod_two_eq_one_iff ((3 * k).choose k) (n.choose k)
  rcases Nat.mod_two_eq_zero_or_one ((3 * k).choose k * n.choose k) with hz | ho
  · rw [hz, Nat.cast_zero, independentWeight, ite_eq_right]
    exact fun ⟨hn, hk, _⟩ => by
      have := hpar.mpr ⟨h.mpr hk, (choose_mod_two_eq_one_iff n k).mpr hn⟩
      omega
  · rw [ho, Nat.cast_one, independentWeight, ite_eq_left]
    obtain ⟨h₁, h₂⟩ := hpar.mp ho
    exact ⟨(choose_mod_two_eq_one_iff n k).mp h₂, h.mp h₁, by simp⟩

private theorem independentWeight_bit (n k : ℕ) (b d prev : Bool) :
    independentWeight (Nat.bit b n) (Nat.bit d k) prev =
      if d && (!b || prev) then 0 else independentWeight n k d := by
  classical
  simp only [independentWeight, forall_testBit_bit, Nat.testBit_bit_zero, Nat.testBit_bit_succ]
  cases b <;> cases d <;> cases prev <;> simp [and_left_comm, and_comm]

private noncomputable def independentCount (n : ℕ) (prev : Bool) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), independentWeight n k prev

private theorem independentCount_bit (n : ℕ) (b prev : Bool) :
    independentCount (Nat.bit b n) prev = independentCount n false +
      if b && !prev then independentCount n true else 0 := by
  have hbound : Nat.bit b n + 1 ≤ (n + 1) * 2 := by cases b <;> simp [Nat.bit_val] <;> omega
  have hpad : independentCount (Nat.bit b n) prev =
      ∑ k ∈ Finset.range ((n + 1) * 2), independentWeight (Nat.bit b n) k prev := by
    classical
    apply Finset.sum_subset (Finset.range_mono hbound)
    intro k _ hk
    rw [independentWeight, ite_eq_right]
    exact fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_testBit h.1)))
  rw [hpad, Finset.sum_range, ← Fintype.sum_equiv
    (finProdFinEquiv : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2)) _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have hpair (k : Fin (n + 1)) :
      (∑ d : Fin 2, independentWeight (Nat.bit b n) (finProdFinEquiv (k, d)).val prev) =
        independentWeight n k false + if b && !prev then independentWeight n k true else 0 := by
    simp only [Fin.sum_univ_two, finProdFinEquiv_apply_val, Fin.val_zero, Fin.val_one, zero_add]
    rw [Nat.add_comm 1, ← Nat.bit_true_apply, ← Nat.bit_false_apply,
      independentWeight_bit, independentWeight_bit]
    cases b <;> cases prev <;> simp
  simp_rw [hpair, Finset.sum_add_distrib]
  cases b <;> cases prev <;> simp [independentCount, Finset.sum_range]

-- For an unfinished run of length c, ending in a zero contributes fib (c+1),
-- and ending in a one contributes fib c. At c = 0 only the former state occurs.
private theorem fibRunProduct (n c : ℕ) :
    ((bitRunLengths (Nat.digits 2 n) c).map (fun i => (Nat.fib (i + 2) : ℤ))).prod =
      (Nat.fib (c + 1) : ℤ) * independentCount n false +
        (Nat.fib c : ℤ) * independentCount n true := by
  have hfib (k : ℕ) : (Nat.fib (k + 2) : ℤ) = Nat.fib (k + 1) + Nat.fib k := by
    rw [Nat.fib_add_two, Nat.cast_add, add_comm]
  have hcount (prev : Bool) : independentCount 0 prev = 1 := by
    rw [independentCount, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp [independentWeight]
  have hzero (c : ℕ) :
      ((bitRunLengths (Nat.digits 2 0) c).map (fun i => (Nat.fib (i + 2) : ℤ))).prod =
        (Nat.fib (c + 1) : ℤ) * independentCount 0 false +
          (Nat.fib c : ℤ) * independentCount 0 true := by
    by_cases hc : c = 0
    · simp [hc, bitRunLengths, hcount]
    · simp [hc, bitRunLengths, hcount, hfib]
  induction n using Nat.binaryRec generalizing c with
  | zero => exact hzero c
  | bit b n ih =>
    by_cases hbit : Nat.bit b n = 0
    · simpa only [hbit] using hzero c
    rw [Nat.digits_eq_cons_digits_div (by decide) hbit, Nat.bit_mod_two, Nat.bit_div_two,
      independentCount_bit, independentCount_bit]
    cases b
    · simp only [Bool.toNat_false, bitRunLengths, zero_ne_one, Bool.false_and,
        Bool.false_eq_true, ite_false, add_zero]
      by_cases hc : c = 0
      · simpa [hc] using ih 0
      · rw [ite_eq_right hc, List.map_cons, List.prod_cons, ih 0, hfib, add_mul]
        simp
    · simp only [Bool.toNat_true, bitRunLengths, ite_true, Bool.true_and, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ite_false, add_zero]
      rw [ih (c + 1), hfib c, mul_add, add_mul]
      ac_rfl

/-- **Rampersad–Wiebe Theorem 3.** Let $(F_j)_{j \ge 0}$ be the Fibonacci numbers, $F_0 = 0$,
$F_1 = 1$, and let $T$ be the run length transform of $S(i) = F_{i+2}$, i.e. of
$1, 2, 3, 5, 8, \dots$. Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{3k}{k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 3. -/
public theorem runLengthTransform_choose_three_mul_fib (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((3 * k).choose k * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (Nat.fib (i + 2) : ℤ)) n := by
  rw [Nat.cast_sum]
  simp_rw [cast_choose_three_term]
  simpa [runLengthTransform, binaryRunLengths, independentCount] using (fibRunProduct n 0).symm

end MetaMathlibExt
