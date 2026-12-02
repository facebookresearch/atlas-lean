/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
public import Mathlib.Data.Set.Finite.Basic
import MathlibExt.NumberTheory.RepintegerCongruences
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Infinitely many Sierpiński repunits modulo 641

For a natural base `b > 2` congruent to `1`, `147`, `265` or `378` modulo `641`, and not
congruent to `1` modulo `5`, there are infinitely many Sierpiński numbers among its positive-length
repunits. We choose a progression of lengths whose repunits are `1` modulo the six covering primes
paired with the nonzero classes and `-1` modulo `641`, paired with the zero class modulo `64`.

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes, Leif Schaumann
  and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*, INTEGERS 26 (2026),
  Article A12, pp. 7–8, Theorem 3.11 and Corollary 3.12.
  https://math.colgate.edu/~integers/aa12/aa12.pdf
* The geometric sum is the one-digit case of `repinteger_eq_sum` in
  `MathlibExt.NumberTheory.RepintegerCongruences`. The length bound follows
  `MathlibExt.NumberTheory.InfiniteSierpinskiRepintegers`. The finite residue-class
  check follows `isRiesel_of_residues` in
  `MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne`.
-/

namespace MetaMathlibExt

open Nat

private theorem cast_repunit_as_geom_sum {b t p : ℕ} (hb : 2 < b) :
    (repstring b 1 0 t : ZMod p) = ∑ i ∈ Finset.range t, (b : ZMod p) ^ i := by
  have hdigits : Nat.digits b 1 = [1] := Nat.digits_of_lt b 1 (by decide) (by omega)
  have hB : 2 ≤ b ^ (Nat.digits b 1).length := by
    simpa only [hdigits, List.length_singleton, pow_one] using hb.le
  rw [repinteger_eq_sum hB, hdigits, List.length_singleton, pow_one, one_mul]
  simp only [Nat.cast_sum, Nat.cast_pow]

private theorem cast_repunit_eq_of_power {b t p : ℕ} [Fact p.Prime] (hb : 2 < b)
    (hne : (b : ZMod p) ≠ 1) {u : ZMod p}
    (hpow : (b : ZMod p) ^ t - 1 = u * ((b : ZMod p) - 1)) :
    (repstring b 1 0 t : ZMod p) = u := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [cast_repunit_as_geom_sum hb, geom_sum_mul, hpow]

private theorem cast_repunit_of_base_one {b t p : ℕ} (hb : 2 < b) (h : (b : ZMod p) = 1) :
    (repstring b 1 0 t : ZMod p) = t := by
  simp [cast_repunit_as_geom_sum hb, h]

-- A length congruent to 1 modulo both p - 1 and p works in every residue of b.
-- When b is not 1 mod p, we only need the congruence modulo p - 1.
private theorem cast_repunit_one_of_period {b t p L : ℕ} (hb : 2 < b) (ht : 0 < t)
    (hp : p.Prime) (htL : t ≡ 1 [MOD L]) (hperiod : p - 1 ∣ L)
    (hbase : b ≡ 1 [MOD p] → p ∣ L) :
    (repstring b 1 0 t : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hone : (b : ZMod p) = 1
  · have hbp : b ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff b 1 p).mp (by simpa using hone)
    rw [cast_repunit_of_base_one hb hone]
    simpa using (ZMod.natCast_eq_natCast_iff t 1 p).mpr (htL.of_dvd (hbase hbp))
  · apply cast_repunit_eq_of_power hb hone
    suffices (b : ZMod p) ^ t = b by rw [this, one_mul]
    by_cases hzero : (b : ZMod p) = 0
    · simp [hzero, ht.ne']
    · simpa only [pow_one] using
        pow_eq_pow_of_modEq (htL.of_dvd hperiod) (ZMod.pow_card_sub_one_eq_one hzero)

-- The lcm of 2, the six p - 1, and the five p other than 5 for the nonzero classes.
private def repunitLengthModulus : ℕ := 6581761817926884389486592

private theorem repunit_length_modEq (a j : ℕ) :
    1 + repunitLengthModulus * (a + 3205 * j) ≡ 1 [MOD repunitLengthModulus] := by
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right repunitLengthModulus (a + 3205 * j))).add_left 1

-- The step `3205 * repunitLengthModulus` is divisible by both 641 and 640.
private theorem repunit_length_offset_modEq {m : ℕ} (hm : m ∣ repunitLengthModulus * 3205)
    (a j : ℕ) :
    1 + repunitLengthModulus * (a + 3205 * j) ≡ 1 + repunitLengthModulus * a [MOD m] := by
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc]
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_trans hm (dvd_mul_right _ j))).add_left
      (1 + repunitLengthModulus * a)

private theorem cast_repunit_neg_one_of_reduced_power {b t c e : ℕ} (hb : 2 < b)
    (hc : b ≡ c [MOD 641]) (ht : t ≡ e [MOD 640]) (hc₀ : (c : ZMod 641) ≠ 0)
    (hc₁ : (c : ZMod 641) ≠ 1) (hcert : c ^ e + c ≡ 2 [MOD 641]) :
    (repstring b 1 0 t : ZMod 641) = -1 := by
  let : Fact (Nat.Prime 641) := ⟨by norm_num⟩
  have hbc := (ZMod.natCast_eq_natCast_iff b c 641).mpr hc
  apply cast_repunit_eq_of_power hb (by rwa [hbc])
  have hpower : (c : ZMod 641) ^ e + (c : ZMod 641) = 2 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff (c ^ e + c) 2 641).mpr hcert
  rw [hbc, pow_eq_pow_of_modEq ht (ZMod.pow_card_sub_one_eq_one hc₀), eq_sub_of_add_eq hpower]
  simp only [neg_one_mul, neg_sub]
  ring

-- Reduce the three power certificates to a 128th power followed by small products.
private theorem repunit_power_certificate {c d e : ℕ} (hd : c ^ 128 ≡ d [MOD 641])
    (he : d ^ e * c + c ≡ 2 [MOD 641]) : c ^ (128 * e + 1) + c ≡ 2 [MOD 641] := by
  rw [pow_succ, pow_mul]
  exact (((hd.pow e).mul_right c).add_right c).trans he

private theorem exists_repunit_length_offset {b c : ℕ} (hb : 2 < b)
    (hc : c ∈ ({1, 147, 265, 378} : Finset ℕ)) (hbc : b ≡ c [MOD 641]) :
    ∃ a : ℕ, ∀ j : ℕ,
      (repstring b 1 0 (1 + repunitLengthModulus * (a + 3205 * j)) : ZMod 641) = -1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨440, fun j => ?_⟩
    have hbase : (b : ZMod 641) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff b 1 641).mpr hbc
    rw [cast_repunit_of_base_one hb hbase]
    have ht := (repunit_length_offset_modEq (m := 641) (by decide) 440 j).trans
      (by decide : 1 + repunitLengthModulus * 440 ≡ 640 [MOD 641])
    exact ((ZMod.natCast_eq_natCast_iff _ 640 641).mpr ht).trans (by decide)
  · refine ⟨2, fun j => cast_repunit_neg_one_of_reduced_power hb hbc ?_ (by decide)
      (by decide) (repunit_power_certificate (d := 562) (e := 3) (by decide) (by decide))⟩
    exact (repunit_length_offset_modEq (by decide) 2 j).trans (by decide)
  · refine ⟨1, fun j => cast_repunit_neg_one_of_reduced_power hb hbc ?_ (by decide)
      (by decide) (repunit_power_certificate (d := 562) (e := 4) (by decide) (by decide))⟩
    exact (repunit_length_offset_modEq (by decide) 1 j).trans (by decide)
  · refine ⟨3, fun j => cast_repunit_neg_one_of_reduced_power hb hbc ?_ (by decide)
      (by decide) (repunit_power_certificate (d := 531) (e := 2) (by decide) (by decide))⟩
    exact (repunit_length_offset_modEq (by decide) 3 j).trans (by decide)

private def repunitCoverPrime (i : Fin 6) : ℕ := ![3, 5, 17, 257, 65537, 6700417] i

private theorem repunit_cover_prime_facts (i : Fin 6) :
    let p := repunitCoverPrime i
    p.Prime ∧ p ≤ 6700417 ∧ p - 1 ∣ repunitLengthModulus ∧
      (p ≠ 5 → p ∣ repunitLengthModulus) ∧ p ∣ 2 ^ (2 ^ (i : ℕ)) + 1 := by
  fin_cases i <;> refine ⟨?_, by decide, by decide, by decide, by decide⟩ <;>
    norm_num [repunitCoverPrime]

private theorem repunit_exponent_cover (n : ℕ) :
    n ≡ 0 [MOD 64] ∨ ∃ i : Fin 6, n ≡ 2 ^ (i : ℕ) [MOD 2 ^ ((i : ℕ) + 1)] := by
  have hcover : ∀ c : Fin 64, (c : ℕ) = 0 ∨
      ∃ i : Fin 6, (c : ℕ) ≡ 2 ^ (i : ℕ) [MOD 2 ^ ((i : ℕ) + 1)] := by decide
  have hn := (Nat.mod_modEq n 64).symm
  rcases hcover ⟨n % 64, Nat.mod_lt n (by decide)⟩ with h0 | ⟨i, hi⟩
  · change n % 64 = 0 at h0
    exact Or.inl (h0 ▸ hn)
  · have hd : 2 ^ ((i : ℕ) + 1) ∣ 64 := by fin_cases i <;> decide
    exact Or.inr ⟨i, (hn.of_dvd hd).trans hi⟩

private theorem sierpinski_of_repunit_cover {b t : ℕ} (hb : 2 < b) (ht : 6700417 < t)
    (htN : t ≤ repstring b 1 0 t) (htmod : t ≡ 1 [MOD repunitLengthModulus]) (h5 : ¬ b ≡ 1 [MOD 5])
    (h641 : (repstring b 1 0 t : ZMod 641) = -1) :
    IsSierpinskiNumber (repstring b 1 0 t) := by
  have htpos : 0 < t := by omega
  have hodd := cast_repunit_one_of_period hb htpos Nat.prime_two htmod (by decide)
    (fun _ => by decide)
  refine ⟨ZMod.natCast_eq_one_iff_odd.mp hodd, fun n _ => ?_⟩
  have hlarge : 6700417 < repstring b 1 0 t * 2 ^ n + 1 := by
    calc
      6700417 < t := ht
      _ ≤ repstring b 1 0 t := htN
      _ ≤ repstring b 1 0 t * 2 ^ n := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ repstring b 1 0 t * 2 ^ n + 1 := Nat.le_succ _
  rcases repunit_exponent_cover n with hn | ⟨i, hi⟩
  · have hperiod : (2 : ZMod 641) ^ 64 = 1 := by decide
    have hnPow := pow_eq_pow_of_modEq hn hperiod
    have hd : 641 ∣ repstring b 1 0 t * 2 ^ n + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp [hnPow, h641]
    exact Nat.not_prime_of_dvd_of_lt hd (by decide) (lt_trans (by decide) hlarge)
  · obtain ⟨hp, hple, hperiod, hmul, hhalf⟩ := repunit_cover_prime_facts i
    have hbase : b ≡ 1 [MOD repunitCoverPrime i] → repunitCoverPrime i ∣ repunitLengthModulus := by
      intro h
      apply hmul
      exact fun he => h5 (he ▸ h)
    have hN := cast_repunit_one_of_period hb htpos hp htmod hperiod hbase
    have hhalf' : (2 : ZMod (repunitCoverPrime i)) ^ (2 ^ (i : ℕ)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff _ _).mpr hhalf
    have hfull : (2 : ZMod (repunitCoverPrime i)) ^ (2 ^ ((i : ℕ) + 1)) = 1 := by
      rw [pow_succ (2 : ℕ), pow_mul, hhalf']
      simp
    have hnPow := pow_eq_pow_of_modEq hi hfull
    have hd : repunitCoverPrime i ∣ repstring b 1 0 t * 2 ^ n + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp [hnPow, hN, hhalf']
    exact Nat.not_prime_of_dvd_of_lt hd hp.two_le (hple.trans_lt hlarge)

/-- **Infinitely many Sierpiński repunits in bases $b \equiv 1, 147, 265, 378 \pmod{641}$ with
$b \not\equiv 1 \pmod 5$.** Let $b > 2$ be a natural number with $b \equiv c \pmod{641}$ for some
$c \in \{1, 147, 265, 378\}$ and $b \not\equiv 1 \pmod 5$. Then there are infinitely many
Sierpiński numbers among the $b$-repunits $(b^t - 1)/(b - 1)$ with $t \ge 1$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Corollary 3.12
(`integers-2026-A12-cor-3-12`). -/
public theorem infinite_sierpinski_repunits_mod_641 {b : ℕ} (hb : 2 < b)
    (h641 : ∃ c ∈ ({1, 147, 265, 378} : Finset ℕ), b ≡ c [MOD 641]) (h5 : ¬ b ≡ 1 [MOD 5]) :
    {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧ N = repstring b 1 0 t ∧ IsSierpinskiNumber N}.Infinite := by
  obtain ⟨c, hc, hbc⟩ := h641
  obtain ⟨a, ha⟩ := exists_repunit_length_offset hb hc hbc
  apply Set.infinite_of_forall_exists_gt
  intro N
  let j := N + 6700417
  let t := 1 + repunitLengthModulus * (a + 3205 * j)
  have hjt : j < t := by
    have h₁ : j ≤ 3205 * j := Nat.le_mul_of_pos_left _ (by decide)
    have h₂ : a + 3205 * j ≤ repunitLengthModulus * (a + 3205 * j) :=
      Nat.le_mul_of_pos_left _ (by decide)
    dsimp only [t]
    omega
  have ht : 6700417 < t := lt_of_le_of_lt (Nat.le_add_left _ _) hjt
  have hdigits : Nat.digits b 1 = [1] := Nat.digits_of_lt b 1 (by decide) (by omega)
  have hB : 2 ≤ b ^ (Nat.digits b 1).length := by
    simpa only [hdigits, List.length_singleton, pow_one] using hb.le
  have htN : t ≤ repstring b 1 0 t := by
    rw [repinteger_eq_sum hB, hdigits, List.length_singleton, pow_one, one_mul]
    calc
      t = ∑ _i ∈ Finset.range t, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range t, b ^ i :=
        Finset.sum_le_sum fun i _ => Nat.one_le_pow i b (by omega)
  refine ⟨repstring b 1 0 t, ⟨t, by omega, rfl, ?_⟩, ?_⟩
  · exact sierpinski_of_repunit_cover hb ht htN (repunit_length_modEq a j) h5 (ha j)
  · have hNt : N < t := lt_of_le_of_lt (Nat.le_add_right _ _) hjt
    exact hNt.trans_le htN

end MetaMathlibExt
