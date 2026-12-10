/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality

/-! # Strong Lucas pseudoprimes among the terms of a Lucas sequence

This module proves `isStrongLucasPseudoprime_natAbs_lucasU`, using discriminant-factor
reciprocity and the criterion for Lucas pseudoprimes of odd rank.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 6.2.
-/

namespace MetaMathlibExt

private theorem rank_natAbs_eq (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm : 3 ≤ m) :
    lucasRankOfAppearance L (lucasU L m).natAbs = m := by
  have hd : ((lucasU L m).natAbs : ℤ) ∣ lucasU L m := Int.natAbs_dvd_self
  have hle := lucasRankOfAppearance_le_of_dvd L (by omega) hd
  have hs := lucasRankOfAppearance_spec L ⟨m, by omega, hd⟩
  apply le_antisymm hle
  by_contra hlt
  have hf := not_lucasU_dvd_lucasU_of_lt L hP hD m hm _ hs.1 (by omega)
  exact hf (Int.natAbs_dvd.mp hs.2)

private theorem natAbs_gt_one (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm : 3 ≤ m) :
    1 < (lucasU L m).natAbs := by
  have hg := (lucas_abs_strictMono_of_discr_pos L hP hD).1
  have htwo : (1 : ℤ) ≤ |lucasU L 2| := by
    rw [lucasU_two]
    have := abs_pos.mpr hP
    omega
  have hthree := hg 2 (by omega)
  norm_num only at hthree
  have hb : (1 : ℤ) < |lucasU L m| := by
    induction m, hm using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      have := hg n (by omega)
      omega
  rw [← Int.natCast_natAbs] at hb
  exact_mod_cast hb

private theorem composite_term (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm : 5 ≤ m) (hmodd : Odd m)
    (hcomp : m.Prime → ¬ (lucasU L m).natAbs.Prime) :
    ¬ (lucasU L m).natAbs.Prime := by
  by_cases hp : m.Prime
  · exact hcomp hp
  · obtain ⟨d, hdm, hd, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    have hdo : Odd d := hmodd.of_dvd_nat hdm
    have hd3 : 3 ≤ d := by obtain ⟨k, hk⟩ := hdo; omega
    have hU := (lucasU_dvd_and_lucasV_dvd_of_dvd L d m hdm).1
    intro hprime
    have he := hprime.eq_one_or_self_of_dvd _ (Int.natAbs_dvd_natAbs.mpr hU)
    rcases he with he | he
    · have := natAbs_gt_one L hP hD d hd3
      omega
    · have hback : lucasU L m ∣ lucasU L d := Int.natAbs_dvd_natAbs.mp (by rw [he])
      exact not_lucasU_dvd_lucasU_of_lt L hP hD m (by omega) d (by omega) hdlt hback

private theorem term_coprime_q (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (m : ℕ) (hm : 0 < m) : IsCoprime (lucasU L m) L.q := by
  have hp := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction n with
  | zero => exact isCoprime_one_left
  | succ n ih =>
    change IsCoprime (lucasU L (n + 2)) L.q
    rw [lucasU_add_two]
    simpa only [sub_eq_add_neg, neg_mul, mul_comm (lucasU L n) L.q] using
      (hp.mul_left (ih (by omega))).add_mul_right_left (-lucasU L n)

private theorem candidate_data (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm5 : 5 ≤ m) (hmodd : Odd m)
    (hmD : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → Odd L.q → ¬ 3 ∣ m) (hcomp : m.Prime → ¬ (lucasU L m).natAbs.Prime) :
    Odd (lucasU L m).natAbs ∧ 1 < (lucasU L m).natAbs ∧
      ¬ (lucasU L m).natAbs.Prime ∧
      Int.gcd (lucasU L m).natAbs (L.q * (L.p ^ 2 - 4 * L.q)) = 1 ∧
      lucasRankOfAppearance L (lucasU L m).natAbs = m := by
  have hP : L.p ≠ 0 := by
    intro hz
    simp only [hz, zero_mul, Int.gcd_zero_right, Int.natAbs_natCast] at hmD
    omega
  have hdata := odd_lucasU_coprime_discr L hcop hP m hmodd hmD h3
  have hQ := term_coprime_q L hcop m (by omega)
  have hQD := hQ.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hdata.2.2.1)
  have hg := Int.isCoprime_iff_gcd_eq_one.mp hQD
  refine ⟨Int.natAbs_odd.mpr hdata.1, natAbs_gt_one L hP hD m (by omega),
    composite_term L hP hD m hm5 hmodd hcomp, ?_, rank_natAbs_eq L hP hD m (by omega)⟩
  simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using hg

private theorem odd_term_pos (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm : Odd m) : 0 < lucasU L m := by
  by_cases hp : 0 < L.p
  · exact (lucas_abs_strictMono_of_discr_pos L hP hD).2.2.1 hp |>.1 m
      (by obtain ⟨k, hk⟩ := hm; omega)
  · let K : LucasSequenceParams := ⟨-L.p, L.q, L.q_ne_zero⟩
    have hp' : 0 < K.p := by dsimp [K]; omega
    have hd' : 0 < K.p ^ 2 - 4 * K.q := by dsimp [K]; nlinarith
    have hpos := (lucas_abs_strictMono_of_discr_pos K (by omega) hd').2.2.1 hp' |>.1 m
      (by obtain ⟨k, hk⟩ := hm; omega)
    have he := (lucasU_lucasV_neg_p L m).1
    rw [pow_succ, hm.neg_one_pow] at he
    simp only [neg_mul_neg, one_mul] at he
    change 0 < lucasU ⟨-L.p, L.q, L.q_ne_zero⟩ m at hpos
    rwa [he] at hpos

private theorem scaled_term_mod_discr (L : LucasSequenceParams) (a : ℕ)
    (ha : (a : ℤ) ∣ L.p ^ 2 - 4 * L.q) (n : ℕ) :
    (2 : ZMod a) ^ n * (lucasU L (n + 1) : ZMod a) =
      (n + 1 : ℕ) * (L.p : ZMod a) ^ n := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mpr ha
  have hz' : (L.p : ZMod a) ^ 2 - 4 * L.q = 0 := by
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using hz
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, lucasU_add_two]
    push_cast
    simp only [pow_succ, Nat.add_assoc] at ih1 ⊢
    push_cast at ih0 ih1
    linear_combination 2 * (L.p : ZMod a) * ih1 - (L.p : ZMod a) ^ 2 * ih0 +
      (2 : ZMod a) ^ n * (lucasU L (n + 1) : ZMod a) * hz'

private theorem jacobi_odd_discr_factor (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q)
    (m : ℕ) (hm : Odd m) (hU : Odd (lucasU L m).natAbs)
    (a : ℕ) (ha : a % 4 = 1) (had : (a : ℤ) ∣ L.p ^ 2 - 4 * L.q) :
    jacobiSym (a : ℤ) (lucasU L m).natAbs = jacobiSym (a : ℤ) m := by
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  have haoz : Odd (a : ℤ) := by exact_mod_cast hao
  have hpc := (gcd_p_discr_dvd_four L.p L.q hcop).2 a haoz had
  have htc := Int.isCoprime_iff_gcd_eq_one.mp haoz.isCoprime_two.symm
  have hu : ((lucasU L m).natAbs : ℤ) = lucasU L m := by
    rw [Int.natCast_natAbs, abs_of_pos (odd_term_pos L hP hD m hm)]
  rw [jacobiSym.quadratic_reciprocity_one_mod_four ha hU,
    jacobiSym.quadratic_reciprocity_one_mod_four ha hm, hu]
  obtain ⟨k, rfl⟩ := hm
  have hs := scaled_term_mod_discr L a had (2 * k)
  have hsm : (2 ^ k : ℤ) ^ 2 * lucasU L (2 * k + 1) ≡
      ((2 * k + 1 : ℕ) : ℤ) * (L.p ^ k) ^ 2 [ZMOD a] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ a).mp
    push_cast
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hs
  have hj := jacobiSym.mod_left' hsm.eq
  have ht : Int.gcd (2 ^ k) a = 1 := Int.isCoprime_iff_gcd_eq_one.mp
    ((Int.isCoprime_iff_gcd_eq_one.mpr htc).pow_left)
  have hp : Int.gcd (L.p ^ k) a = 1 := Int.isCoprime_iff_gcd_eq_one.mp
    ((Int.isCoprime_iff_gcd_eq_one.mpr hpc).pow_left)
  simpa only [jacobiSym.mul_left, jacobiSym.sq_one' ht, jacobiSym.sq_one' hp,
    one_mul, mul_one] using hj

private theorem prime_term_modEq (L : LucasSequenceParams) (m : ℕ)
    (hm : m.Prime) (ho : Odd m) :
    lucasU L m ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD m] := by
  let : Fact m.Prime := ⟨hm⟩
  let A := QuadraticAlgebra (ZMod m) (-(L.q : ZMod m)) (L.p : ZMod m)
  let w : A := QuadraticAlgebra.omega
  have hrel : w ^ 2 = (L.p : A) * w - (L.q : A) := by
    ext <;> simp [w, A, pow_two]
  have hpow (n : ℕ) : (w ^ n).im = (lucasU L n : ZMod m) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [lucasU, QuadraticAlgebra.im_one]
    | one => simp [w, lucasU]
    | more n ih0 ih1 =>
      have he : w ^ (n + 2) = (L.p : A) * w ^ (n + 1) - (L.q : A) * w ^ n := by
        rw [pow_add, hrel, pow_succ]
        ring
      have hi := congrArg QuadraticAlgebra.im he
      dsimp [A] at hi
      simpa only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, mul_zero, zero_mul,
        add_zero, ih0, ih1, lucasU_add_two, Int.cast_sub, Int.cast_mul] using hi
  let v : A := 2 * w - L.p
  have hv : v ^ 2 = (L.p ^ 2 - 4 * L.q : ℤ) := by
    dsimp [v]
    push_cast
    linear_combination 4 * hrel
  have hchar : CharP A m :=
    charP_of_injective_algebraMap (QuadraticAlgebra.algebraMap_injective) m
  let := hchar
  have hmform : m = 2 * (m / 2) + 1 := by have := Nat.odd_iff.mp ho; omega
  have hF : (2 * w) ^ m = (L.p : A) + (L.p ^ 2 - 4 * L.q : ℤ) ^ (m / 2) * v := by
    calc
      (2 * w) ^ m = ((L.p : A) + v) ^ m := by congr 1; dsimp [v]; ring
      _ = (L.p : A) ^ m + v ^ m := add_pow_char _ _ m
      _ = (L.p : A) + (L.p ^ 2 - 4 * L.q : ℤ) ^ (m / 2) * v := by
        have hc : (L.p : A) ^ m = L.p := by
          change (algebraMap (ZMod m) A (L.p : ZMod m)) ^ m = _
          rw [← map_pow, ZMod.pow_card]
          rfl
        rw [hc]
        calc
          (L.p : A) + v ^ m = (L.p : A) + v ^ (2 * (m / 2) + 1) := by rw [← hmform]
          _ = _ := by rw [pow_succ, pow_mul, hv]
  have ht : (2 : A) ^ m = 2 := by
    change (algebraMap (ZMod m) A 2) ^ m = _
    rw [← map_pow, ZMod.pow_card]
    rfl
  rw [← Int.cast_pow] at hF
  have hi := congrArg QuadraticAlgebra.im hF
  rw [mul_pow, ht] at hi
  have htwo : (2 : ZMod m) ≠ 0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff 2 m).mp hz
    have hdiv := (Nat.dvd_prime Nat.prime_two).mp this
    rcases hdiv with h | h
    · exact hm.ne_one h
    · have := Nat.odd_iff.mp ho
      omega
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  apply mul_left_cancel₀ htwo
  dsimp [A] at hi
  norm_num [v, w, A, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, hpow] at hi
  simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, mul_comm] using hi

private theorem odd_term_mod_eight (L : LucasSequenceParams)
    (hp : L.p ≡ 2 [ZMOD 4]) (hq : L.q ≡ -1 [ZMOD 8]) (k : ℕ) :
    (lucasU L (2 * k + 1) : ZMod 8) = (-1 : ZMod 8) ^ k * (2 * k + 1 : ℕ) := by
  have hp8 : L.p % 8 = 2 ∨ L.p % 8 = 6 := by have := hp.eq; omega
  have hq8 : (L.q : ZMod 8) = -1 := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hq
  have hps : (L.p : ZMod 8) ^ 2 = 4 := by
    rw [← ZMod.intCast_mod L.p 8]
    norm_num only
    rcases hp8 with h | h <;> rw [h] <;> decide
  have hvs : (lucasV L 2 : ZMod 8) = 6 := by
    simp only [lucasV, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [← pow_two, hps, hq8]
    decide
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one =>
    norm_num only
    rw [lucasU_three]
    push_cast
    rw [hps, hq8]
    decide
  | more k ih0 ih1 =>
    have hr := congrArg (fun z : ℤ => (z : ZMod 8))
      ((subsequence_secondOrderRecurrence L (lucasU L) (lucasU_add_two L) 2 1
        (by decide)).1 k)
    push_cast at hr
    rw [hr, hvs, hq8, ih0, ih1]
    push_cast
    simp only [pow_succ]
    have h8 : (8 : ZMod 8) = 0 := by decide
    linear_combination -(-1 : ZMod 8) ^ k * (2 * (k : ZMod 8) + 3) * h8

private theorem jacobi_two_odd_term (L : LucasSequenceParams)
    (hp : L.p ≡ 2 [ZMOD 4]) (hq : L.q ≡ -1 [ZMOD 8])
    (m : ℕ) (hm : Odd m) (hU : Odd (lucasU L m).natAbs)
    (hpos : 0 < lucasU L m) :
    jacobiSym 2 (lucasU L m).natAbs = jacobiSym 2 m := by
  rw [jacobiSym.at_two hU, jacobiSym.at_two hm]
  have hu : ((lucasU L m).natAbs : ℤ) = lucasU L m := by
    rw [Int.natCast_natAbs, abs_of_pos hpos]
  change ZMod.χ₈ ((lucasU L m).natAbs : ℤ) = ZMod.χ₈ (m : ℤ)
  rw [hu]
  obtain ⟨k, rfl⟩ := hm
  have hs := odd_term_mod_eight L hp hq k
  have he := congrArg ZMod.χ₈ hs
  rw [map_mul, map_pow] at he
  have hneg : ZMod.χ₈ (-1 : ZMod 8) = 1 := by decide
  simpa only [hneg, one_pow, one_mul, Int.cast_natCast] using he

private theorem jacobi_discr_term (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q)
    (m : ℕ) (hm : Odd m) (hU : Odd (lucasU L m).natAbs)
    (hPQ : Odd L.p ∨ (L.p ≡ 0 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 4]) ∨
      (L.p ≡ 2 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 8])) :
    jacobiSym (L.p ^ 2 - 4 * L.q) (lucasU L m).natAbs =
      jacobiSym (L.p ^ 2 - 4 * L.q) m := by
  rcases hPQ with hp | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · let a : ℕ := (L.p ^ 2 - 4 * L.q).natAbs
    have ha : (a : ℤ) = L.p ^ 2 - 4 * L.q := by
      dsimp [a]
      rw [Int.natCast_natAbs, abs_of_pos hD]
    have hamod : a % 4 = 1 := by
      have hz : (a : ℤ) % 4 = 1 := by
        obtain ⟨k, hk⟩ := hp
        have he : L.p ^ 2 - 4 * L.q = 4 * (k * k + k - L.q) + 1 := by rw [hk]; ring
        rw [ha, he]
        omega
      exact_mod_cast hz
    simpa only [ha] using jacobi_odd_discr_factor L hcop hP hD m hm hU a hamod
      (by rw [ha])
  · let a : ℕ := (4 * (L.p / 4) ^ 2 - L.q).natAbs
    have hpe : L.p = 4 * (L.p / 4) := by have := hp.eq; omega
    have hd : L.p ^ 2 - 4 * L.q = 4 * (4 * (L.p / 4) ^ 2 - L.q) := by
      conv_lhs => rw [hpe]
      ring
    have ha : (a : ℤ) = 4 * (L.p / 4) ^ 2 - L.q := by
      dsimp [a]
      rw [Int.natCast_natAbs, abs_of_pos (by nlinarith [hD])]
    have hamod : a % 4 = 1 := by
      have hz : (a : ℤ) % 4 = 1 := by rw [ha]; have := hq.eq; omega
      exact_mod_cast hz
    rw [hd, ← ha, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_four hU, jacobiSym.at_four hm, one_mul, one_mul]
    exact jacobi_odd_discr_factor L hcop hP hD m hm hU a hamod
      (by rw [hd, ← ha]; exact dvd_mul_left _ _)
  · let c : ℤ := L.p / 2
    have hpe : L.p = 2 * c := by dsimp [c]; have := hp.eq; omega
    have hco : Odd c := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, c = 2 * k + 1 := by
        refine ⟨L.p / 4, ?_⟩
        dsimp [c]
        have := hp.eq
        omega
      exact ⟨k, hk⟩
    have hd8 : (c ^ 2 - L.q) % 8 = 2 := by
      obtain ⟨k, hk⟩ := hco
      have hs : c ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
        have hk2 : 2 ∣ k * (k + 1) := by
          rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact ⟨j * (k + 1), by rw [hj]; ring⟩
          · exact ⟨k * (j + 1), by rw [hj]; ring⟩
        have he := Int.mul_ediv_cancel' hk2
        rw [hk]
        nlinarith
      rw [hs]
      have := hq.eq
      omega
    let a : ℕ := ((c ^ 2 - L.q) / 2).natAbs
    have hde : c ^ 2 - L.q = 2 * ((c ^ 2 - L.q) / 2) := by omega
    have hd : L.p ^ 2 - 4 * L.q = 8 * ((c ^ 2 - L.q) / 2) := by
      rw [hpe]
      nlinarith [hde]
    have ha : (a : ℤ) = (c ^ 2 - L.q) / 2 := by
      dsimp [a]
      rw [Int.natCast_natAbs, abs_of_pos (by nlinarith [hD])]
    have hamod : a % 4 = 1 := by
      have hz : (a : ℤ) % 4 = 1 := by rw [ha]; omega
      exact_mod_cast hz
    have he : L.p ^ 2 - 4 * L.q = 4 * (2 * (a : ℤ)) := by rw [ha]; nlinarith [hd]
    simp only [he, jacobiSym.mul_left, jacobiSym.at_four hU, jacobiSym.at_four hm, one_mul]
    rw [jacobi_two_odd_term L hp hq m hm hU (odd_term_pos L hP hD m hm),
      jacobi_odd_discr_factor L hcop hP hD m hm hU a hamod
        (by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)]

/-- **Strong Lucas pseudoprimes among the terms $|U_m|$.** Let $P, Q$ be integers with
$\gcd(P, Q) = 1$ such that the Lucas pair $(P, Q)$ is nondegenerate and $D = P^2 - 4Q > 0$, and
let $U_n$ be the Lucas sequence of $(P, Q)$. Suppose that $P$ is odd, or $P \equiv 0 \pmod 4$ and
$Q \equiv -1 \pmod 4$, or $P \equiv 2 \pmod 4$ and $Q \equiv -1 \pmod 8$. Let $m \ge 5$ be an
odd prime or a Lucas pseudoprime of the second kind with parameters $P, Q$, such that
$\gcd(m, PQD) = 1$, such that $3 \nmid m$ if $P$ and $Q$ are both odd, and such that $|U_m|$ is
not prime if $m$ is prime. Then $|U_m|$ is a strong Lucas pseudoprime with parameters $P, Q$.

The source states the result for $N_1 = U_m$, which is positive by its Lemma 6.1.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.2 (`integers-2025-A107-thm-6-2`). -/
public theorem isStrongLucasPseudoprime_natAbs_lucasU
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm5 : 5 ≤ m)
    (hm : (m.Prime ∧ Odd m) ∨ IsLucasPseudoprimeSecondKind L m)
    (hmD : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → Odd L.q → ¬ 3 ∣ m) (hcomp : m.Prime → ¬ (lucasU L m).natAbs.Prime)
    (hPQ : Odd L.p ∨ (L.p ≡ 0 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 4]) ∨
      (L.p ≡ 2 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 8])) :
    IsStrongLucasPseudoprime L (lucasU L m).natAbs
    := by
  have hmodd : Odd m := hm.elim (fun h => h.2) (fun h => h.1)
  obtain ⟨hodd, hgt, hprime, hQD, hrank⟩ :=
    candidate_data L hcop hD m hm5 hmodd hmD h3 hcomp
  have hP : L.p ≠ 0 := by
    intro hz
    simp only [hz, zero_mul, Int.gcd_zero_right, Int.natAbs_natCast] at hmD
    omega
  have hJ := jacobi_discr_term L hcop hP hD m hmodd hodd hPQ
  have hUm : lucasU L m ≡ jacobiSym (L.p ^ 2 - 4 * L.q) m [ZMOD m] := by
    rcases hm with ⟨hp, ho⟩ | h
    · exact prime_term_modEq L m hp ho
    · exact h.2.2.2.2
  have hN : ((lucasU L m).natAbs : ℤ) = lucasU L m := by
    rw [Int.natCast_natAbs, abs_of_pos (odd_term_pos L hP hD m hmodd)]
  have hc : ((lucasU L m).natAbs : ℤ) ≡
      jacobiSym (L.p ^ 2 - 4 * L.q) (lucasU L m).natAbs [ZMOD m] := by
    simpa only [hN, hJ] using hUm
  have hDj := Int.isCoprime_iff_gcd_eq_one.mp
    (Int.isCoprime_iff_gcd_eq_one.mpr hQD).of_mul_right_right.symm
  have hi : 0 ≤ ((lucasU L m).natAbs : ℤ) -
      jacobiSym (L.p ^ 2 - 4 * L.q) (lucasU L m).natAbs := by
    rcases jacobiSym.eq_one_or_neg_one hDj with h | h <;> rw [h] <;> omega
  have hmi : m ∣ lucasPseudoprimeIndex L (lucasU L m).natAbs := by
    apply Int.natCast_dvd_natCast.mp
    rw [lucasPseudoprimeIndex, Int.toNat_of_nonneg hi]
    exact Int.modEq_iff_dvd.mp hc.symm
  have hdiv := (lucasU_dvd_and_lucasV_dvd_of_dvd L m _ hmi).1
  apply isStrongLucasPseudoprime_of_odd_lucasRankOfAppearance L hL _
    ⟨hodd, hgt, hprime, hQD, Int.natAbs_dvd_self.trans hdiv⟩
  rwa [hrank]

end MetaMathlibExt
