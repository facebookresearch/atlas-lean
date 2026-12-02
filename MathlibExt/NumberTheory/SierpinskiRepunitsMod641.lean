/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.SierpinskiRieselRepdigits
import MathlibExt.NumberTheory.RepintegerCongruences
import MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Infinitely many Sierpiński repunits from primitive prime divisors

Fix `τ`, primitive prime divisors `p j` of `2 ^ (2 ^ j) - 1` for `1 ≤ j ≤ τ`, and a primitive
prime divisor `q ≠ p τ` of `2 ^ (2 ^ τ) - 1`. If a base `b > 2` with `q ∤ b` satisfies the
theorem's congruence conditions modulo the `p j` and `q`, then infinitely many positive-length
`b`-repunits are Sierpiński numbers. We choose a progression of lengths whose repunits are `1`
modulo each `p j` and `-1` modulo `q`. An exponent that is an odd multiple of `2 ^ (j - 1)` then
gives the divisor `p j`, and a multiple of `2 ^ τ` gives the divisor `q`.

In particular, for a natural base `b > 2` congruent to `1`, `147`, `265` or `378` modulo `641`,
and not congruent to `1` modulo `5`, there are infinitely many Sierpiński numbers among its
positive-length repunits. This is the case `τ = 6` and `q = 641`, with the covering primes `3`,
`5`, `17`, `257`, `65537` and `6700417`.

## Main results

* `MetaMathlibExt.infinite_sierpinski_repunits_of_primitive_divisors`
* `MetaMathlibExt.infinite_sierpinski_repunits_mod_641`

## References

* Chris Bispels, Matthew Cohen, Joshua Harrington, Joshua Lowrance, Kaelyn Pontes, Leif Schaumann
  and Tony W. H. Wong, *On Sierpiński and Riesel Repdigits and Repintegers*, INTEGERS 26 (2026),
  Article A12, pp. 7–8, Theorem 3.11 and Corollary 3.12.
  https://math.colgate.edu/~integers/aa12/aa12.pdf
* `MathlibExt.NumberTheory.RepintegerCongruences`, `repinteger_eq_sum`, supplies the geometric sum.
* `MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne`
  supplies `repunit_ge_length` and `two_pow_half_period`.
  Its `infinite_riesel_repunits_of_primitive_divisors` also uses the dyadic split of the exponent
  and a shift of the length beyond all candidate divisors. The finite check for modulus 641
  follows `isRiesel_of_residues` from the same module.
-/

namespace MetaMathlibExt

open Nat

private theorem repunit_eq_quotient {b t : ℕ} (hb : 2 < b) :
    repstring b 1 0 t = (b ^ t - 1) / (b - 1) := by
  have hdigits : Nat.digits b 1 = [1] := Nat.digits_of_lt b 1 (by decide) (by omega)
  have hB : 2 ≤ b ^ (Nat.digits b 1).length := by
    simpa only [hdigits, List.length_singleton, pow_one] using hb.le
  rw [repinteger_eq_sum hB, hdigits, List.length_singleton, pow_one, one_mul, Nat.geomSum_eq hb.le]

private theorem cast_repunit_as_geom_sum {b t p : ℕ} (hb : 2 < b) :
    (repstring b 1 0 t : ZMod p) = ∑ i ∈ Finset.range t, (b : ZMod p) ^ i := by
  rw [repunit_eq_quotient hb, ← Nat.geomSum_eq hb.le]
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

-- The length only needs the period of the base, or p itself when the base is one.
private theorem cast_repunit_one_of_order {b t p L : ℕ} (hb : 2 < b) (ht : 0 < t)
    (hp : p.Prime) (htL : t ≡ 1 [MOD L])
    (hperiod : (b : ZMod p) ≠ 0 → (b : ZMod p) ≠ 1 → orderOf (b : ZMod p) ∣ L)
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
        pow_eq_pow_of_modEq (htL.of_dvd (hperiod hzero hone)) (pow_orderOf_eq_one (b : ZMod p))

private theorem cast_repunit_one_of_period {b t p L : ℕ} (hb : 2 < b) (ht : 0 < t)
    (hp : p.Prime) (htL : t ≡ 1 [MOD L]) (hperiod : p - 1 ∣ L)
    (hbase : b ≡ 1 [MOD p] → p ∣ L) :
    (repstring b 1 0 t : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact cast_repunit_one_of_order hb ht hp htL (fun hzero _ =>
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hzero)).trans hperiod) hbase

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
  refine isSierpinskiNumber_of_proper_divisors (ZMod.natCast_eq_one_iff_odd.mp hodd) (fun n _ => ?_)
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
    exact ⟨641, by decide, lt_trans (by decide) hlarge, hd⟩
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
    exact ⟨repunitCoverPrime i, hp.two_le, hple.trans_lt hlarge, hd⟩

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
  have htN : t ≤ repstring b 1 0 t := repunit_ge_length hb.le
  refine ⟨repstring b 1 0 t, ⟨t, by omega, rfl, ?_⟩, ?_⟩
  · exact sierpinski_of_repunit_cover hb ht htN (repunit_length_modEq a j) h5 (ha j)
  · have hNt : N < t := lt_of_le_of_lt (Nat.le_add_right _ _) hjt
    exact hNt.trans_le htN

private theorem orderOf_zmod_pos_of_not_dvd {b p : ℕ} (hp : p.Prime) (h : ¬ p ∣ b) :
    0 < orderOf (b : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hzero : (b : ZMod p) ≠ 0 := fun hz => h ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ZMod.pow_card_sub_one_eq_one hzero⟩)

-- The extra covering prime keeps its residue on a progression of positive step size.
private theorem exists_repunit_neg_one_progression {b q L : ℕ} (hb : 2 < b) (hq : q.Prime)
    (hbq : ¬ q ∣ b) (hL : 0 < L)
    (hcase : (b ≡ 1 [MOD q] ∧ ¬ q ∣ L) ∨ (¬ b ≡ 1 [MOD q] ∧
      ∃ s : ℕ, (repstring b 1 0 s : ZMod q) = -1 ∧ s ≡ 1 [MOD L])) :
    ∃ a D : ℕ, 0 < D ∧ ∀ i : ℕ,
      a + D * i ≡ 1 [MOD L] ∧ (repstring b 1 0 (a + D * i) : ZMod q) = -1 := by
  let : Fact q.Prime := ⟨hq⟩
  rcases hcase with ⟨hb1, hqL⟩ | ⟨hb1, s, hsq, hsL⟩
  · obtain ⟨a, haL, haq⟩ := Nat.chineseRemainder (hq.coprime_iff_not_dvd.mpr hqL).symm 1 (q - 1)
    refine ⟨a, L * q, mul_pos hL hq.pos, fun i => ⟨?_, ?_⟩⟩
    · exact (Nat.add_modEq_left_iff.mpr
        ((dvd_mul_right L q).trans (dvd_mul_right _ i))).trans haL
    · have hb' : (b : ZMod q) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff b 1 q).mpr hb1
      have hiq : a + L * q * i ≡ q - 1 [MOD q] :=
        (Nat.add_modEq_left_iff.mpr ((dvd_mul_left q L).trans (dvd_mul_right _ i))).trans haq
      rw [cast_repunit_of_base_one hb hb']
      simpa [Nat.cast_sub hq.pos] using (ZMod.natCast_eq_natCast_iff _ _ q).mpr hiq
  · let M := orderOf (b : ZMod q)
    refine ⟨s, L.lcm M, Nat.pos_of_ne_zero (Nat.lcm_ne_zero hL.ne'
      (orderOf_zmod_pos_of_not_dvd hq hbq).ne'), fun i => ⟨?_, ?_⟩⟩
    · exact (Nat.add_modEq_left_iff.mpr
        ((Nat.dvd_lcm_left L M).trans (dvd_mul_right _ i))).trans hsL
    · have hb' : (b : ZMod q) ≠ 1 := fun heq =>
        hb1 ((ZMod.natCast_eq_natCast_iff b 1 q).mp (by simpa using heq))
      have hiM : s + L.lcm M * i ≡ s [MOD M] :=
        Nat.add_modEq_left_iff.mpr ((Nat.dvd_lcm_right L M).trans (dvd_mul_right _ i))
      apply cast_repunit_eq_of_power hb hb'
      rw [pow_eq_pow_of_modEq hiM (pow_orderOf_eq_one (b : ZMod q))]
      have hmul := congrArg (· * ((b : ZMod q) - 1)) hsq
      rwa [cast_repunit_as_geom_sum hb, geom_sum_mul] at hmul

/-- **Infinitely many Sierpiński repunits from primitive divisors of $2^{2^j} - 1$.** Let $\tau$
be a natural number. For $1 \le j \le \tau$ let $p_j$ be a primitive prime divisor of
$2^{2^j} - 1$ in the sequence $(2^m - 1)_{m \ge 0}$, and let $q \ne p_\tau$ be a primitive prime
divisor of $2^{2^\tau} - 1$ in the same sequence. Let $b > 2$ be a natural number with $q \nmid b$.
For $1 \le j \le \tau$ put $\ell_j = 1$ if $p_j \mid b$, $\ell_j = p_j$ if $p_j \nmid b$ and
$b \equiv 1 \pmod{p_j}$, and otherwise $\ell_j = \operatorname{ord}_{p_j}(b)$, the multiplicative
order of $b$ modulo $p_j$; let $L = \operatorname{lcm}(2, \ell_1, \dots, \ell_\tau)$. Suppose that
either (i) $b \equiv 1 \pmod q$ and $q \nmid L$, or (ii) $b \not\equiv 1 \pmod q$ and there is a
natural number $s \equiv 1 \pmod L$ with $(b^s - 1)/(b - 1) \equiv -1 \pmod q$. Then there are
infinitely many Sierpiński numbers among the $b$-repunits $(b^t - 1)/(b - 1)$ with $t \ge 1$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 3.11
(`integers-2026-A12-thm-3-11`). -/
public theorem infinite_sierpinski_repunits_of_primitive_divisors (τ : ℕ) (p : ℕ → ℕ)
    (hp : ∀ j ∈ Finset.Icc 1 τ,
      IntegerSequence.IsPrimitivePrimeDivisor (fun m => (2 : ℤ) ^ m - 1) (2 ^ j) (p j))
    (q : ℕ) (hq : IntegerSequence.IsPrimitivePrimeDivisor (fun m => (2 : ℤ) ^ m - 1) (2 ^ τ) q)
    (hqp : q ≠ p τ) (b : ℕ) (hb : 2 < b) (hbq : ¬ q ∣ b)
    (hcase :
      let ℓ : ℕ → ℕ := fun j =>
        if p j ∣ b then 1 else if b ≡ 1 [MOD p j] then p j else orderOf (b : ZMod (p j))
      let L : ℕ := Nat.lcm 2 ((Finset.Icc 1 τ).lcm ℓ)
      (b ≡ 1 [MOD q] ∧ ¬ q ∣ L) ∨
        (¬ b ≡ 1 [MOD q] ∧ ∃ t : ℕ, (((b ^ t - 1) / (b - 1) : ℕ) : ℤ) ≡ -1 [ZMOD q] ∧
          t ≡ 1 [MOD L])) :
    {N : ℕ | ∃ t : ℕ, 1 ≤ t ∧ N = repstring b 1 0 t ∧ IsSierpinskiNumber N}.Infinite := by
  let S := Finset.Icc 1 τ
  let ℓ (j : ℕ) : ℕ :=
    if p j ∣ b then 1 else if b ≡ 1 [MOD p j] then p j else orderOf (b : ZMod (p j))
  let L := Nat.lcm 2 (S.lcm ℓ)
  have hL : 0 < L := by
    apply Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by decide) ?_)
    refine Finset.lcm_ne_zero_iff.mpr fun j hj => ?_
    by_cases hzero : p j ∣ b
    · simp [ℓ, hzero]
    · by_cases hone : b ≡ 1 [MOD p j]
      · simpa [ℓ, hzero, hone] using (hp j hj).prime.ne_zero
      · simpa [ℓ, hzero, hone] using (orderOf_zmod_pos_of_not_dvd (hp j hj).prime hzero).ne'
  have hqcase : (b ≡ 1 [MOD q] ∧ ¬ q ∣ L) ∨ (¬ b ≡ 1 [MOD q] ∧
      ∃ s : ℕ, (repstring b 1 0 s : ZMod q) = -1 ∧ s ≡ 1 [MOD L]) := by
    rcases hcase with h | ⟨hb1, s, hsq, hsL⟩
    · exact Or.inl h
    · refine Or.inr ⟨hb1, s, ?_, hsL⟩
      rw [repunit_eq_quotient hb]
      simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one] using
        (ZMod.intCast_eq_intCast_iff _ _ q).mpr hsq
  obtain ⟨a, D, hD, hlength⟩ := exists_repunit_neg_one_progression hb hq.prime hbq hL hqcase
  have hqnot : q ∉ S.image p := by
    intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    have hind : (2 : ℕ) ^ j = 2 ^ τ := (heq ▸ hp j hj).unique hq
    have hjτ := pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide) hind
    exact hqp (hjτ ▸ heq.symm)
  let primes := (S.image p).cons q hqnot
  apply Set.infinite_of_forall_exists_gt
  intro bound
  -- Choose a length beyond the requested bound and every covering prime.
  let B := max bound (primes.sup id)
  have le_B {d : ℕ} (hd : d ∈ primes) : d ≤ B :=
    (Finset.le_sup (f := id) hd).trans (le_max_right bound _)
  let t := a + D * (B + 1)
  have hBt : B < t := calc
    B < B + 1 := Nat.lt_succ_self _
    _ ≤ D * (B + 1) := Nat.le_mul_of_pos_left _ hD
    _ ≤ t := Nat.le_add_left ..
  have ht := Nat.zero_le B |>.trans_lt hBt
  obtain ⟨htL, hqres⟩ := hlength (B + 1)
  let N := repstring b 1 0 t
  have htN : t ≤ N := repunit_ge_length hb.le
  refine ⟨N, ⟨t, ht, rfl, ?_⟩, (le_max_left bound _).trans_lt (hBt.trans_le htN)⟩
  have hodd := cast_repunit_one_of_period hb ht Nat.prime_two htL (by simp)
    (fun _ => Nat.dvd_lcm_left 2 (S.lcm ℓ))
  refine isSierpinskiNumber_of_proper_divisors (ZMod.natCast_eq_one_iff_odd.mp hodd)
    (fun n hn => ?_)
  have hsize : B < N * 2 ^ n + 1 := hBt.trans_le (htN.trans
    ((Nat.le_mul_of_pos_right N (by positivity)).trans (Nat.le_succ _)))
  have finish {d : ℕ} (hd : 2 ≤ d) (hdB : d ≤ B)
      (hres : (N : ZMod d) * (2 : ZMod d) ^ n + 1 = 0) :
      ∃ d : ℕ, 2 ≤ d ∧ d < N * 2 ^ n + 1 ∧ d ∣ N * 2 ^ n + 1 := by
    refine ⟨d, hd, hdB.trans_lt hsize, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hres
  by_cases hnτ : 2 ^ τ ∣ n
  · have hpow : (2 : ZMod q) ^ n = 1 := by
      have hperiod : (2 : ZMod q) ^ (2 ^ τ) = 1 := by
        simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one, sub_eq_zero] using
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq.dvd
      obtain ⟨i, hi⟩ := hnτ
      rw [hi, pow_mul, hperiod, one_pow]
    have hNq : (N : ZMod q) = -1 := hqres
    exact finish hq.two_le (le_B (Finset.mem_cons_self _ _)) (by simp [hpow, hNq])
  · obtain ⟨j, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
    have hj : j < τ := by
      by_contra! hj
      exact hnτ (he ▸ (pow_dvd_pow 2 hj).trans (dvd_mul_right (2 ^ j) m))
    have hjS : j + 1 ∈ S := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hj⟩
    let d := p (j + 1)
    have hd := hp (j + 1) hjS
    have hℓ : ℓ (j + 1) ∣ L := (Finset.dvd_lcm hjS).trans (Nat.dvd_lcm_right 2 (S.lcm ℓ))
    have hN : (N : ZMod d) = 1 := by
      refine cast_repunit_one_of_order hb ht hd.prime htL ?_ ?_
      · intro hb0 hb1
        have hb0' : ¬ d ∣ b := fun h => hb0 ((ZMod.natCast_eq_zero_iff _ _).mpr h)
        have hb1' : ¬ b ≡ 1 [MOD d] := fun h =>
          hb1 (by simpa using (ZMod.natCast_eq_natCast_iff b 1 d).mpr h)
        simpa [ℓ, ← show d = p (j + 1) from rfl, hb0', hb1'] using hℓ
      · intro hb1
        by_cases hb0 : d ∣ b
        · have h : d ∣ 1 := (hb1.dvd_iff dvd_rfl).mp hb0
          exact (hd.prime.not_dvd_one h).elim
        · simpa [ℓ, ← show d = p (j + 1) from rfl, hb0, hb1] using hℓ
    have hpow : (2 : ZMod d) ^ n = -1 := by
      rw [he, pow_mul, two_pow_half_period hd]
      simpa only [one_pow] using hm.neg_pow (1 : ZMod d)
    have hdB : d ≤ B := le_B (Finset.mem_cons_of_mem (Finset.mem_image_of_mem p hjS))
    exact finish hd.two_le hdB (by simp [hN, hpow])

end MetaMathlibExt
