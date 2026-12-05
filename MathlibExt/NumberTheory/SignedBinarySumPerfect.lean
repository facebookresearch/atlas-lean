/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.SPerfect
public import MathlibExt.NumberTheory.SignedBinarySum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinitely many `{-1, m}`-perfect numbers and even `{-1, 1}`-perfect numbers

Proves two theorems of Tyler Ross (2024):

* `setOf_isSPerfect_neg_one_infinite` (Corollary 11): for every `m ≥ 1`, there are infinitely many
  positive `{-1, m}`-perfect integers, obtained from `exists_isSPerfect_neg_one_two_pow_mul_prime`
  and Dirichlet's theorem on primes in arithmetic progressions.
* `isSPerfect_neg_one_one_two_pow_mul_iff` (Theorem 15): for every odd non-square `d`, `2^k * d`
  is `{-1, 1}`-perfect for all sufficiently large `k`; conversely, if `2^k * d` (`d ≥ 1`) is
  `{-1, 1}`-perfect, then `d` is not a square.

## References

* Tyler Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*,
  Journal of Integer Sequences 27 (2024), Article 24.7.5, Corollary 11 and Theorem 15.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Ross/ross3.pdf
-/

namespace MetaMathlibExt

@[expose] public section

/-- There are infinitely many (positive) `{-1, m}`-perfect numbers for every
`m ≥ 1`.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Corollary 11 (`jis-2024-24.7.5-cor-11`). -/
public theorem setOf_isSPerfect_neg_one_infinite (m : ℕ) (hm : 1 ≤ m) :
    {n : ℕ | IsSPerfect {-1, (m : ℤ)} n}.Infinite := by
  set β := (m + 1).factorization 2
  set b := (m + 1) / 2 ^ β
  have hm1 : m + 1 ≠ 0 := by omega
  have hpow_dvd : 2 ^ β ∣ m + 1 := Nat.ordProj_dvd (m + 1) 2
  have hm_eq : 2 ^ β * b = m + 1 := Nat.mul_div_cancel' hpow_dvd
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero] at hm_eq
    exact hm1 hm_eq.symm
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb_ne
  have hnot_two : ¬ 2 ∣ b := Nat.not_dvd_ordCompl Nat.prime_two hm1
  have hcop2b : Nat.Coprime 2 b := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot_two
  set α := (β + 1) * b.totient
  have htot_pos : 0 < b.totient := Nat.totient_pos.mpr hb_pos
  have hαβ : β < α := by
    have : β + 1 ≤ (β + 1) * b.totient := Nat.le_mul_of_pos_right _ htot_pos
    omega
  have h2α_nat : 2 ^ α ≡ 1 [MOD b] := by
    have heul : 2 ^ b.totient ≡ 1 [MOD b] := Nat.ModEq.pow_totient hcop2b
    have hpow := heul.pow (β + 1)
    rw [← pow_mul, mul_comm, one_pow] at hpow
    exact hpow
  have h2α_int : (2 : ℤ) ^ α ≡ 1 [ZMOD (b : ℤ)] := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using Int.natCast_modEq_iff.mpr h2α_nat
  set a : ℤ := 2 * (2 ^ (α + 1) - 1) - 1
  have ha_eq : a = 4 * (2 : ℤ) ^ α - 3 := by dsimp only [a]; rw [pow_succ]; ring
  have hcop_two : IsCoprime a (2 : ℤ) := by
    refine ⟨1, -(2 * (2 : ℤ) ^ α - 2), ?_⟩
    rw [ha_eq]
    ring
  have hcop_pow2 : IsCoprime a ((2 : ℤ) ^ (β + 1)) := hcop_two.pow_right
  have hcop_b : IsCoprime a (b : ℤ) := by
    have hmod : a ≡ 1 [ZMOD (b : ℤ)] := by
      rw [ha_eq]
      have h4 := h2α_int.mul_left 4
      have hs := h4.sub_right 3
      simpa using hs
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
    refine ⟨1, -t, ?_⟩
    linarith
  have hcop_q : IsCoprime a ((2 * (m + 1) : ℕ) : ℤ) := by
    have hq_eq : ((2 * (m + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (β + 1) * (b : ℤ) := by
      have : 2 * (m + 1) = 2 ^ (β + 1) * b := by
        rw [← hm_eq, pow_succ]
        ring
      exact_mod_cast this
    rw [hq_eq]
    exact hcop_pow2.mul_right hcop_b
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq N (q := 2 * (m + 1))
    (by omega) hcop_q
  have hpmod' : (p : ℤ) ≡ 2 * (2 ^ (α + 1) - 1) - 1 [ZMOD 2 * ((m : ℤ) + 1)] := by
    simpa [a, Nat.cast_mul, Nat.cast_add] using hpmod
  obtain ⟨k, _, hsp⟩ :=
    exists_isSPerfect_neg_one_two_pow_mul_prime m α p hm hαβ h2α_int hp hpmod'
  refine ⟨2 ^ k * p, ?_, ?_⟩
  · simpa [Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_pow] using hsp
  · have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact lt_of_lt_of_le hpN (Nat.le_mul_of_pos_left p h2k)

private theorem isSPerfect_neg_one_one_two_pow_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ k : ℕ, 1 ≤ k ∧ IsSPerfect {-1, 1} ((2 : ℤ) ^ k * (p : ℤ)) := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  set k := 2 * p + 2
  have hk2 : 2 ≤ k := by omega
  have h2k_gt : 2 * p ≤ 2 ^ k := by
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hN_gt1 : 1 < (((2 : ℤ) ^ k * (p : ℤ)).natAbs) := by
    have hnat : ((2 : ℤ) ^ k * (p : ℤ)).natAbs = 2 ^ k * p := by
      rw [show (2 : ℤ) ^ k * (p : ℤ) = ((2 ^ k * p : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    rw [hnat]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  have hmod_neg : -(2 : ℤ) * (2 ^ k - 1) ≡ 2 [ZMOD 4] := by
    have h4 : (4 : ℤ) ∣ 2 ^ k := by
      have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk2
      exact_mod_cast this
    obtain ⟨q, hq⟩ := h4
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2 * q, ?_⟩
    linarith
  -- Choose target `T` (either `p - 1` or `3 * p - 1`) with `T ≡ 2 [ZMOD 4]`.
  by_cases hmod4 : p % 4 = 3
  · have hT_sum : IsSignedPowTwoSum 1 1 k ((p : ℤ) - 1) := by
      rw [isSignedPowTwoSum_iff 1 1 k le_rfl (by omega)]
      have hk_sub : k - 1 + 1 = k := by omega
      simp only [hk_sub, pow_one, Nat.cast_one, mul_one]
      refine ⟨?_, ?_, ?_⟩
      · have : (2 * p : ℤ) ≤ 2 ^ k := by exact_mod_cast h2k_gt
        linarith
      · have : (2 * p : ℤ) ≤ 2 ^ k := by exact_mod_cast h2k_gt
        linarith
      · have hmod4_eq : (2 : ℤ) * (1 + 1) = 4 := by norm_num
        rw [hmod4_eq]
        refine Int.ModEq.trans ?_ hmod_neg.symm
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-((p / 4 : ℕ) : ℤ), ?_⟩
        have hdiv : p = 4 * (p / 4) + 3 := by omega
        have hdivZ : (p : ℤ) = 4 * (p / 4 : ℕ) + 3 := by exact_mod_cast hdiv
        linarith
    obtain ⟨μ, hμ_mem, hμ_sum⟩ := hT_sum
    refine ⟨k, by omega, hN_gt1, fun d => if p ∣ d then 1 else μ (d.factorization 2), ?_, ?_⟩
    · intro d hd
      by_cases hpd : p ∣ d
      · simp [hpd]
      · simp only [hpd, ite_false]
        rw [Finset.mem_erase, Nat.mem_properDivisors] at hd
        have hnat : ((2 : ℤ) ^ k * (p : ℤ)).natAbs = 2 ^ k * p := by
          rw [show (2 : ℤ) ^ k * (p : ℤ) = ((2 ^ k * p : ℕ) : ℤ) by push_cast; rfl,
            Int.natAbs_natCast]
        rw [hnat] at hd
        have hcop_dp : Nat.Coprime d p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd |>.symm
        have hd_pow2 : d ∣ 2 ^ k := hcop_dp.dvd_of_dvd_mul_right hd.2.1
        obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_pow2
        have hj1 : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd rfl hd.1
          · exact hj
        have hfac : (2 ^ j).factorization 2 = j := by
          simp [Nat.Prime.factorization_pow Nat.prime_two]
        rw [hfac]
        have hm := hμ_mem j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
        simpa using hm
    · have hnat : ((2 : ℤ) ^ k * (p : ℤ)).natAbs = 2 ^ k * p := by
        rw [show (2 : ℤ) ^ k * (p : ℤ) = ((2 ^ k * p : ℕ) : ℤ) by push_cast; rfl,
          Int.natAbs_natCast]
      rw [hnat]
      let S1 := (Finset.Icc 1 k).image (fun j => 2 ^ j)
      let S2 := (Finset.range k).image (fun j => 2 ^ j * p)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_image] at hd1 hd2
        obtain ⟨j₁, _, rfl⟩ := hd1
        obtain ⟨j₂, _, hEq⟩ := hd2
        have hp_dvd : p ∣ 2 ^ j₁ := ⟨2 ^ j₂, by linarith⟩
        have h2 := hp.dvd_of_dvd_pow hp_dvd
        exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h2).symm
      have hpart : (2 ^ k * p).properDivisors.erase 1 = S1 ∪ S2 := by
        ext d
        simp only [Finset.mem_erase, Nat.mem_properDivisors, Finset.mem_union, S1, S2,
          Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨hd1, hdvd, hlt⟩
          by_cases hpd : p ∣ d
          · obtain ⟨q, rfl⟩ := hpd
            have hq_dvd : q ∣ 2 ^ k := by
              rw [mul_comm p q] at hdvd
              exact Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd
            obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
            have hjlt : j < k := by
              rcases eq_or_lt_of_le hjk with rfl | hj
              · rw [mul_comm] at hlt; exact absurd hlt (lt_irrefl _)
              · exact hj
            exact Or.inr ⟨j, hjlt, mul_comm _ _⟩
          · have hcop_dp : Nat.Coprime d p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd |>.symm
            have hd_pow2 : d ∣ 2 ^ k := hcop_dp.dvd_of_dvd_mul_right hdvd
            obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_pow2
            have hj1 : 1 ≤ j := by
              rcases Nat.eq_zero_or_pos j with rfl | hj
              · exact absurd rfl hd1
              · exact hj
            exact Or.inl ⟨j, ⟨hj1, hjk⟩, rfl⟩
        · rintro (⟨j, ⟨hj1, hjk⟩, rfl⟩ | ⟨j, hjlt, rfl⟩)
          · refine ⟨?_, (Nat.pow_dvd_pow 2 hjk).mul_right p, ?_⟩
            · have : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
              omega
            · have hle : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
              nlinarith [Nat.one_le_two_pow (n := k)]
          · refine ⟨?_, mul_dvd_mul_right (Nat.pow_dvd_pow 2 hjlt.le) p, ?_⟩
            · have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              nlinarith
            · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) hjlt) hp.pos
      rw [hpart, Finset.sum_union hdisj]
      have hsum1 : ∑ d ∈ S1, (if p ∣ d then (1 : ℤ) else μ (d.factorization 2)) * (d : ℤ) =
          (p : ℤ) - 1 := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by norm_num) h)]
        rw [hμ_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnp : ¬ p ∣ 2 ^ j := fun h =>
          hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)).symm
        simp [hnp, Nat.Prime.factorization_pow Nat.prime_two]
      have hsum2 : ∑ d ∈ S2, (if p ∣ d then (1 : ℤ) else μ (d.factorization 2)) * (d : ℤ) =
          (p : ℤ) * ((2 : ℤ) ^ k - 1) := by
        rw [Finset.sum_image (fun a _ b _ h =>
          Nat.pow_right_injective (by norm_num) (Nat.eq_of_mul_eq_mul_right hp.pos h))]
        have hterm : ∀ j ∈ Finset.range k,
            (if p ∣ 2 ^ j * p then (1 : ℤ) else μ ((2 ^ j * p).factorization 2)) *
              ((2 ^ j * p : ℕ) : ℤ) = (p : ℤ) * (2 : ℤ) ^ j := by
          intro j _
          rw [ite_eq_left (dvd_mul_left p _)]
          push_cast
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hgeom : ∑ j ∈ Finset.range k, (2 : ℤ) ^ j = (2 : ℤ) ^ k - 1 := by
          have := geom_sum_mul (2 : ℤ) k
          linarith
        rw [hgeom]
      rw [hsum1, hsum2]
      ring
  · have hmod4' : p % 4 = 1 := by omega
    have hT_sum : IsSignedPowTwoSum 1 1 k (3 * (p : ℤ) - 1) := by
      rw [isSignedPowTwoSum_iff 1 1 k le_rfl (by omega)]
      have hk_sub : k - 1 + 1 = k := by omega
      simp only [hk_sub, pow_one, Nat.cast_one, mul_one]
      refine ⟨?_, ?_, ?_⟩
      · have : (2 * p : ℤ) ≤ 2 ^ k := by exact_mod_cast h2k_gt
        linarith
      · have : (2 * p : ℤ) ≤ 2 ^ k := by exact_mod_cast h2k_gt
        linarith
      · have hmod4_eq : (2 : ℤ) * (1 + 1) = 4 := by norm_num
        rw [hmod4_eq]
        refine Int.ModEq.trans ?_ hmod_neg.symm
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(3 * (p / 4 : ℕ) : ℤ), ?_⟩
        have hdiv : p = 4 * (p / 4) + 1 := by omega
        have hdivZ : (p : ℤ) = 4 * (p / 4 : ℕ) + 1 := by exact_mod_cast hdiv
        linarith
    obtain ⟨μ, hμ_mem, hμ_sum⟩ := hT_sum
    refine ⟨k, by omega, hN_gt1,
      fun d => if d = p then -1 else if p ∣ d then 1 else μ (d.factorization 2), ?_, ?_⟩
    · intro d hd
      by_cases hdp : d = p
      · simp [hdp]
      · by_cases hpd : p ∣ d
        · simp [hdp, hpd]
        · simp only [hdp, hpd, ite_false]
          rw [Finset.mem_erase, Nat.mem_properDivisors] at hd
          have hnat : ((2 : ℤ) ^ k * (p : ℤ)).natAbs = 2 ^ k * p := by
            rw [show (2 : ℤ) ^ k * (p : ℤ) = ((2 ^ k * p : ℕ) : ℤ) by push_cast; rfl,
              Int.natAbs_natCast]
          rw [hnat] at hd
          have hcop_dp : Nat.Coprime d p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd |>.symm
          have hd_pow2 : d ∣ 2 ^ k := hcop_dp.dvd_of_dvd_mul_right hd.2.1
          obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_pow2
          have hj1 : 1 ≤ j := by
            rcases Nat.eq_zero_or_pos j with rfl | hj
            · exact absurd rfl hd.1
            · exact hj
          have hfac : (2 ^ j).factorization 2 = j := by
            simp [Nat.Prime.factorization_pow Nat.prime_two]
          rw [hfac]
          have hm := hμ_mem j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
          simpa using hm
    · have hnat : ((2 : ℤ) ^ k * (p : ℤ)).natAbs = 2 ^ k * p := by
        rw [show (2 : ℤ) ^ k * (p : ℤ) = ((2 ^ k * p : ℕ) : ℤ) by push_cast; rfl,
          Int.natAbs_natCast]
      rw [hnat]
      let S1 := (Finset.Icc 1 k).image (fun j => 2 ^ j)
      let S2 := (Finset.range k).image (fun j => 2 ^ j * p)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_image] at hd1 hd2
        obtain ⟨j₁, _, rfl⟩ := hd1
        obtain ⟨j₂, _, hEq⟩ := hd2
        have hp_dvd : p ∣ 2 ^ j₁ := ⟨2 ^ j₂, by linarith⟩
        exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd)).symm
      have hpart : (2 ^ k * p).properDivisors.erase 1 = S1 ∪ S2 := by
        ext d
        simp only [Finset.mem_erase, Nat.mem_properDivisors, Finset.mem_union, S1, S2,
          Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨hd1, hdvd, hlt⟩
          by_cases hpd : p ∣ d
          · obtain ⟨q, rfl⟩ := hpd
            have hq_dvd : q ∣ 2 ^ k := by
              rw [mul_comm p q] at hdvd
              exact Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd
            obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
            have hjlt : j < k := by
              rcases eq_or_lt_of_le hjk with rfl | hj
              · rw [mul_comm] at hlt; exact absurd hlt (lt_irrefl _)
              · exact hj
            exact Or.inr ⟨j, hjlt, mul_comm _ _⟩
          · have hcop_dp : Nat.Coprime d p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd |>.symm
            have hd_pow2 : d ∣ 2 ^ k := hcop_dp.dvd_of_dvd_mul_right hdvd
            obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_pow2
            have hj1 : 1 ≤ j := by
              rcases Nat.eq_zero_or_pos j with rfl | hj
              · exact absurd rfl hd1
              · exact hj
            exact Or.inl ⟨j, ⟨hj1, hjk⟩, rfl⟩
        · rintro (⟨j, ⟨hj1, hjk⟩, rfl⟩ | ⟨j, hjlt, rfl⟩)
          · refine ⟨?_, (Nat.pow_dvd_pow 2 hjk).mul_right p, ?_⟩
            · have : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
              omega
            · have hle : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
              nlinarith [Nat.one_le_two_pow (n := k)]
          · refine ⟨?_, mul_dvd_mul_right (Nat.pow_dvd_pow 2 hjlt.le) p, ?_⟩
            · have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              nlinarith
            · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) hjlt) hp.pos
      rw [hpart, Finset.sum_union hdisj]
      have hsum1 : ∑ d ∈ S1,
          (if d = p then (-1 : ℤ) else if p ∣ d then 1 else μ (d.factorization 2)) * (d : ℤ) =
          3 * (p : ℤ) - 1 := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by norm_num) h)]
        rw [hμ_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnp : ¬ p ∣ 2 ^ j := fun h =>
          hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)).symm
        have hne : 2 ^ j ≠ p := fun h => hnp (h ▸ dvd_refl p)
        simp [hne, hnp, Nat.Prime.factorization_pow Nat.prime_two]
      have hsum2 : ∑ d ∈ S2,
          (if d = p then (-1 : ℤ) else if p ∣ d then 1 else μ (d.factorization 2)) * (d : ℤ) =
          (p : ℤ) * ((2 : ℤ) ^ k - 3) := by
        rw [Finset.sum_image (fun a _ b _ h =>
          Nat.pow_right_injective (by norm_num) (Nat.eq_of_mul_eq_mul_right hp.pos h))]
        have h0mem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem]
        have h0val : (if 2 ^ 0 * p = p then (-1 : ℤ) else if p ∣ 2 ^ 0 * p then 1 else
            μ ((2 ^ 0 * p).factorization 2)) * ((2 ^ 0 * p : ℕ) : ℤ) = -(p : ℤ) := by
          simp
        rw [h0val]
        have hrest : ∀ j ∈ (Finset.range k).erase 0,
            (if 2 ^ j * p = p then (-1 : ℤ) else if p ∣ 2 ^ j * p then 1 else
              μ ((2 ^ j * p).factorization 2)) * ((2 ^ j * p : ℕ) : ℤ) = (p : ℤ) * (2 : ℤ) ^ j := by
          intro j hj
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hne : 2 ^ j * p ≠ p := by
            intro heq
            have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
            have h2j : 2 ≤ 2 ^ j :=
              le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
            nlinarith [hp.pos]
          rw [ite_eq_right hne, ite_eq_left (dvd_mul_left p _)]
          push_cast
          ring
        rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum]
        have hgeom : ∑ j ∈ (Finset.range k).erase 0, (2 : ℤ) ^ j = (2 : ℤ) ^ k - 2 := by
          have hall : ∑ j ∈ Finset.range k, (2 : ℤ) ^ j = (2 : ℤ) ^ k - 1 := by
            have := geom_sum_mul (2 : ℤ) k
            linarith
          have hsplit := Finset.add_sum_erase (Finset.range k) (fun j => (2 : ℤ) ^ j) h0mem
          simp only [pow_zero] at hsplit
          linarith
        rw [hgeom]
        ring
      rw [hsum1, hsum2]
      ring

private theorem isSPerfect_neg_one_one_mul_coprime {n : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime n.natAbs m) (hsp : IsSPerfect {-1, 1} n) :
    IsSPerfect {-1, 1} (n * (m : ℤ)) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simpa using hsp
    · set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime hm1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      set e := m.factorization q
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd hq_prime (by omega) hq_dvd
      have hqe_dvd : q ^ e ∣ m := Nat.ordProj_dvd m q
      set m' := m / q ^ e
      have hm_eq : q ^ e * m' = m := Nat.mul_div_cancel' hqe_dvd
      have hm'_pos : 1 ≤ m' := by
        by_cases h0 : m' = 0
        · rw [h0, mul_zero] at hm_eq; omega
        · exact Nat.pos_of_ne_zero h0
      have hm'_lt : m' < m := by
        have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq_prime.one_lt (by omega)
        nlinarith
      have hcop' : Nat.Coprime n.natAbs m' :=
        hcop.coprime_dvd_right ⟨q ^ e, by linarith⟩
      have hsp' : IsSPerfect {-1, 1} (n * (m' : ℤ)) := ih m' hm'_lt hm'_pos hcop' hsp
      have hq_not_dvd_m' : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq_prime (by omega)
      have hq_not_dvd_n : ¬ (q : ℤ) ∣ n := by
        intro hqdn
        have hqdn_nat : q ∣ n.natAbs := Int.ofNat_dvd_left.mp hqdn
        have : q ∣ Nat.gcd n.natAbs m := Nat.dvd_gcd hqdn_nat hq_dvd
        rw [hcop] at this
        exact hq_prime.ne_one (Nat.dvd_one.mp this)
      have hq_not_dvd_nm' : ¬ (q : ℤ) ∣ n * (m' : ℤ) := by
        intro h
        have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
        rcases hqZ.dvd_or_dvd h with h1 | h2
        · exact hq_not_dvd_n h1
        · exact hq_not_dvd_m' (Int.ofNat_dvd.mp h2)
      have hlift := (isSPerfect_neg_one_one_mul_prime_pow (n * (m' : ℤ)) q hq_prime
        hq_not_dvd_nm').1 hsp' e he_pos
      have heq : n * (m' : ℤ) * (q : ℤ) ^ e = n * (m : ℤ) := by
        rw [← hm_eq]
        push_cast
        ring
      rwa [heq] at hlift

private theorem odd_card_divisors_sq (r : ℕ) (hr : 1 ≤ r) : Odd (r * r).divisors.card := by
  have hr_mem : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right r r, by positivity⟩
  set L := (r * r).divisors.filter (fun d => d < r)
  set U := (r * r).divisors.filter (fun d => r < d)
  have hcard_LU : L.card = U.card := by
    refine Finset.card_bij (fun d _ => r * r / d) ?_ ?_ ?_
    · intro d hd
      simp only [L, U, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by positivity)
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, ?_⟩
      have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hd.1.1
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [L, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (r * r / d₁) = r * r := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (r * r / d₂) = r * r := Nat.mul_div_cancel' hd₂.1.1
      have hq_pos : 0 < r * r / d₁ := by
        have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1.1 (by positivity)
        exact Nat.div_pos (Nat.le_of_dvd (by positivity) hd₁.1.1) hd₁_pos
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
    · intro d hd
      simp only [L, U, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      have hd_pos : 0 < d := by omega
      have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hd.1.1
      refine ⟨r * r / d, ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, by nlinarith⟩, ?_⟩
      exact Nat.div_eq_of_eq_mul_left (by nlinarith) hmul.symm
  have hdisj1 : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [L, U, Finset.mem_filter] at h1 h2
    omega
  have hr_not_mem : r ∉ L ∪ U := by
    simp [L, U]
  have hunion : (r * r).divisors = insert r (L ∪ U) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_union, L, U, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy d r with h | rfl | h
      · exact Or.inr (Or.inl ⟨hd, h⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hd, h⟩)
    · rintro (rfl | ⟨hd, _⟩ | ⟨hd, _⟩)
      · exact hr_mem
      · exact hd
      · exact hd
  rw [hunion, Finset.card_insert_of_notMem hr_not_mem, Finset.card_union_of_disjoint hdisj1,
    hcard_LU]
  exact ⟨U.card, by omega⟩

/-- Even `{-1, 1}`-perfect numbers: if `d ≥ 1` is odd and not a square, then
`2^k d` is `{-1, 1}`-perfect for all sufficiently large `k`; conversely, if
`2^k d` is `{-1, 1}`-perfect for some `k ≥ 0` and `d ≥ 1`, then `d` is not a
square.

Source: Ross, *A Perfect Number Generalization and Some Euclid-Euler Type Results*, JIS 27 (2024),
Article 24.7.5, Theorem 15 (`jis-2024-24.7.5-thm-15`). "All but finitely many
`k ≥ 1`" is written as "for all `k ≥ K`" for some `K`. -/
public theorem isSPerfect_neg_one_one_two_pow_mul_iff :
    (∀ d : ℕ, Odd d → ¬ IsSquare d →
      ∃ K, ∀ k ≥ K, IsSPerfect {-1, 1} (2 ^ k * d)) ∧
    (∀ k d : ℕ, 1 ≤ d → IsSPerfect {-1, 1} (2 ^ k * d) → ¬ IsSquare d) := by
  constructor
  · intro d hd_odd hd_nsq
    have hd_pos : 0 < d := by
      rcases hd_odd with ⟨t, rfl⟩
      omega
    have hex_odd_fac : ∃ p ∈ d.primeFactors, Odd (d.factorization p) := by
      by_contra hall
      push Not at hall
      apply hd_nsq
      let r := ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)
      refine ⟨r, ?_⟩
      have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hd_pos.ne').symm
      rw [hprod]
      dsimp only [r]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_add]
      congr 1
      rcases hall p hp with ⟨m, hm⟩
      omega
    obtain ⟨p, hp_mem, hp_odd_exp⟩ := hex_odd_fac
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      have h2d : 2 ∣ d := hp_dvd
      rcases hd_odd with ⟨t, rfl⟩
      omega
    set e := d.factorization p
    have he_odd : Odd e := hp_odd_exp
    rcases he_odd with ⟨r, hr⟩
    set d' := d / p ^ e
    have hpe_dvd : p ^ e ∣ d := Nat.ordProj_dvd d p
    have hd_eq : p ^ e * d' = d := Nat.mul_div_cancel' hpe_dvd
    have hd'_pos : 1 ≤ d' := by
      by_cases h0 : d' = 0
      · rw [h0, mul_zero] at hd_eq; omega
      · exact Nat.pos_of_ne_zero h0
    have hp_not_dvd_d' : ¬ p ∣ d' := Nat.not_dvd_ordCompl hp hd_pos.ne'
    obtain ⟨k₀, hk₀_pos, hsp_base⟩ := isSPerfect_neg_one_one_two_pow_mul_odd_prime hp hp2
    have hpn : ¬ (p : ℤ) ∣ (2 : ℤ) ^ k₀ := by
      intro h
      have hnat : p ∣ 2 ^ k₀ := Int.ofNat_dvd.mp h
      exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hnat)).symm
    have hsp_pe : IsSPerfect {-1, 1} ((2 : ℤ) ^ k₀ * (p : ℤ) ^ e) := by
      have h := (isSPerfect_neg_one_one_mul_prime_pow ((2 : ℤ) ^ k₀) p hp hpn).2
        hsp_base (r + 1) (by omega)
      have he_eq : 2 * (r + 1) - 1 = e := by omega
      rwa [he_eq] at h
    have hcop_d' : Nat.Coprime ((2 : ℤ) ^ k₀ * (p : ℤ) ^ e).natAbs d' := by
      have hnat : ((2 : ℤ) ^ k₀ * (p : ℤ) ^ e).natAbs = 2 ^ k₀ * p ^ e := by
        rw [show (2 : ℤ) ^ k₀ * (p : ℤ) ^ e = ((2 ^ k₀ * p ^ e : ℕ) : ℤ) by push_cast; rfl,
          Int.natAbs_natCast]
      rw [hnat]
      have hd'_odd : Odd d' := by
        have hmul : Odd (p ^ e * d') := hd_eq ▸ hd_odd
        exact (Nat.odd_mul.mp hmul).2
      have hcop2 : Nat.Coprime (2 ^ k₀) d' :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          rcases hd'_odd with ⟨t, ht⟩; omega)).pow_left k₀
      have hcopp : Nat.Coprime (p ^ e) d' :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hp_not_dvd_d').pow_left e
      exact hcop2.mul_left hcopp
    have hsp_d : IsSPerfect {-1, 1} ((2 : ℤ) ^ k₀ * (d : ℤ)) := by
      have h := isSPerfect_neg_one_one_mul_coprime hd'_pos hcop_d' hsp_pe
      have heq : (2 : ℤ) ^ k₀ * (p : ℤ) ^ e * (d' : ℤ) = (2 : ℤ) ^ k₀ * (d : ℤ) := by
        rw [← hd_eq]
        push_cast
        ring
      rwa [heq] at h
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => simpa using hsp_d
    | succ m ih =>
      have h2 := isSPerfect_neg_one_one_two_mul _ ih
      have heq : 2 * ((2 : ℤ) ^ (k₀ + m) * (d : ℤ)) = (2 : ℤ) ^ (k₀ + (m + 1)) * (d : ℤ) := by
        rw [← add_assoc, pow_succ]
        ring
      rwa [heq] at h2
  · intro k d hd_pos hsp hsq
    obtain ⟨r, rfl⟩ := hsq
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      · simp at hd_pos
      · exact h
    set a := r.factorization 2
    set r₀ := r / 2 ^ a
    have hr_eq : 2 ^ a * r₀ = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r 2)
    have hr₀_pos : 1 ≤ r₀ := by
      by_cases h0 : r₀ = 0
      · rw [h0, mul_zero] at hr_eq; omega
      · exact Nat.pos_of_ne_zero h0
    have hr₀_odd : Odd r₀ := by
      have hnot2 : ¬ 2 ∣ r₀ := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      exact Nat.odd_iff.mpr (by omega)
    rw [isSPerfect_neg_one_one_iff_signed_divisor_sum_zero] at hsp
    obtain ⟨_, c, hc, _, _, hsum⟩ := hsp
    set N := 2 ^ k * (r * r)
    have hnat : ((2 : ℤ) ^ k * ((r * r : ℕ) : ℤ)).natAbs = N := by
      rw [show (2 : ℤ) ^ k * ((r * r : ℕ) : ℤ) = ((N : ℕ) : ℤ) by
        dsimp only [N]; push_cast; rfl, Int.natAbs_natCast]
    rw [hnat] at hc hsum
    have hN_eq : N = 2 ^ (k + 2 * a) * (r₀ * r₀) := by
      dsimp only [N]
      rw [← hr_eq]
      ring
    -- Reduce `∑ e ∈ N.divisors, c e * e = 0` modulo 2.
    have hsum_even : (2 : ℤ) ∣ ∑ e ∈ N.divisors, (e : ℤ) := by
      have hdiff : (2 : ℤ) ∣ ∑ e ∈ N.divisors, (c e - 1) * (e : ℤ) := by
        refine Finset.dvd_sum fun e he => ?_
        rcases hc e he with h1 | h1 <;> rw [h1]
        · exact ⟨-(e : ℤ), by ring⟩
        · exact ⟨0, by ring⟩
      have hrew : ∑ e ∈ N.divisors, (c e - 1) * (e : ℤ) =
          (∑ e ∈ N.divisors, c e * (e : ℤ)) - ∑ e ∈ N.divisors, (e : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hrew, hsum, zero_sub, dvd_neg] at hdiff
      exact hdiff
    have hodd_filter : N.divisors.filter (fun e => Odd e) = (r₀ * r₀).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨heN, _⟩, he_odd⟩
        have hcop2 : Nat.Coprime e (2 ^ (k + 2 * a)) :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
            rcases he_odd with ⟨t, rfl⟩; omega)).symm.pow_right _
        rw [hN_eq] at heN
        exact ⟨hcop2.dvd_of_dvd_mul_left heN, by positivity⟩
      · rintro ⟨he, _⟩
        refine ⟨⟨?_, by rw [hN_eq]; positivity⟩, ?_⟩
        · rw [hN_eq]
          exact dvd_mul_of_dvd_right he _
        · exact Odd.of_dvd_nat (hr₀_odd.mul hr₀_odd) he
    have hcard_even : (2 : ℤ) ∣ ((r₀ * r₀).divisors.card : ℤ) := by
      have hsplit : ∑ e ∈ N.divisors, (e : ℤ) =
          (∑ e ∈ N.divisors.filter (fun e => Odd e), (e : ℤ)) +
            ∑ e ∈ N.divisors.filter (fun e => ¬ Odd e), (e : ℤ) :=
        (Finset.sum_filter_add_sum_filter_not N.divisors (fun e => Odd e) _).symm
      have heven_part : (2 : ℤ) ∣ ∑ e ∈ N.divisors.filter (fun e => ¬ Odd e), (e : ℤ) := by
        refine Finset.dvd_sum fun e he => ?_
        have hnot := (Finset.mem_filter.mp he).2
        have hev : Even e := Nat.not_odd_iff_even.mp hnot
        rcases hev with ⟨t, rfl⟩
        exact ⟨(t : ℤ), by push_cast; ring⟩
      have hodd_part : (2 : ℤ) ∣ ∑ e ∈ (r₀ * r₀).divisors, (e : ℤ) := by
        rw [hodd_filter] at hsplit
        have h1 : ∑ e ∈ (r₀ * r₀).divisors, (e : ℤ) =
            (∑ e ∈ N.divisors, (e : ℤ)) -
              ∑ e ∈ N.divisors.filter (fun e => ¬ Odd e), (e : ℤ) := by linarith
        rw [h1]
        exact dvd_sub hsum_even heven_part
      have hdiff_one : (2 : ℤ) ∣ ∑ e ∈ (r₀ * r₀).divisors, ((e : ℤ) - 1) := by
        refine Finset.dvd_sum fun e he => ?_
        have he_odd : Odd e := Odd.of_dvd_nat (hr₀_odd.mul hr₀_odd) (Nat.mem_divisors.mp he).1
        rcases he_odd with ⟨t, rfl⟩
        exact ⟨(t : ℤ), by push_cast; ring⟩
      have hrew : ∑ e ∈ (r₀ * r₀).divisors, ((e : ℤ) - 1) =
          (∑ e ∈ (r₀ * r₀).divisors, (e : ℤ)) - ((r₀ * r₀).divisors.card : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hrew] at hdiff_one
      have hsub := dvd_sub hodd_part hdiff_one
      simpa using hsub
    have hcard_odd := odd_card_divisors_sq r₀ hr₀_pos
    rcases hcard_odd with ⟨t, ht⟩
    rcases hcard_even with ⟨s, hs⟩
    have : (2 * t + 1 : ℤ) = 2 * s := by
      have htZ : ((r₀ * r₀).divisors.card : ℤ) = 2 * t + 1 := by exact_mod_cast ht
      linarith
    omega

end

end MetaMathlibExt
