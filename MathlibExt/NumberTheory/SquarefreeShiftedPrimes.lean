/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.CardIntervalMod
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarsh
import MathlibExt.NumberTheory.PrimeNumberTheoremAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend

/-!
# Squarefree values of linear forms at primes

For positive coprime natural numbers `A` and `B`, infinitely many primes `p` make
`A * p + B` squarefree. The proof is adapted from the Formal-Math repository's formalization of
Lenny Jones, *Monogenic strictly-Perron polynomials* (2025), arXiv:2508.18946v1.

The proof bounds the primes excluded by small prime squares using the prime number
theorem in arithmetic progressions. Brun–Titchmarsh and a count of integers in an
arithmetic progression give a summable bound for the remaining exclusions.
-/

open Filter Finset
open scoped Topology
open MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshWanted (brun_titchmarsh)
open MathlibExt.NumberTheory.PrimeNumberTheoremAPWanted (tendsto_primeCountingMod_mul_log_div)

namespace Nat

private noncomputable def badResidue (A B q : ℕ) : ℕ :=
  (-(B : ZMod (q ^ 2)) * (A : ZMod (q ^ 2))⁻¹).val

private lemma badResidue_spec {A B q : ℕ} (hq : q.Prime) (hc : q.Coprime (A * B)) :
    (badResidue A B q).Coprime (q ^ 2) ∧
      ∀ p, q ^ 2 ∣ A * p + B ↔ p ≡ badResidue A B q [MOD q ^ 2] := by
  let : NeZero (q ^ 2) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let a : ZMod (q ^ 2) := A
  let b : ZMod (q ^ 2) := B
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime A _).2 ((hc.of_dvd_right (dvd_mul_right A B)).symm.pow_right 2)
  have hb : IsUnit b := (ZMod.isUnit_iff_coprime B _).2 ((hc.of_dvd_right (dvd_mul_left B A)).symm.pow_right 2)
  have hai : a * a⁻¹ = 1 := ZMod.mul_inv_of_unit a ha
  have hz : (badResidue A B q : ZMod (q ^ 2)) = -b * a⁻¹ := ZMod.natCast_zmod_val _
  have hzUnit : IsUnit (-b * a⁻¹) := hb.neg.mul
    (isUnit_of_dvd_one ⟨a, (ZMod.inv_mul_of_unit a ha).symm⟩)
  refine ⟨(ZMod.isUnit_iff_coprime _ _).1 (hz.symm ▸ hzUnit), ?_⟩
  intro p
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ← ZMod.natCast_eq_natCast_iff, hz]
  change a * (p : ZMod (q ^ 2)) + b = 0 ↔ (p : ZMod (q ^ 2)) = -b * a⁻¹
  rw [add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    rw [← h, mul_right_comm, hai, one_mul]
  · rintro h
    rw [h, mul_left_comm, hai, mul_one]

private lemma square_divisor_coprime {A B p q : ℕ} (hB : 0 < B) (hc : A.Coprime B)
    (hp : p.Prime) (hpB : B < p) (hq : q.Prime) (hdiv : q ^ 2 ∣ A * p + B) :
    q.Coprime (A * B) := by
  have hqdiv : q ∣ A * p + B := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hdiv
  have hnA : ¬q ∣ A := by
    intro hqA
    have hqB : q ∣ B := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hqA p)).mpr hqdiv
    exact (hq.coprime_iff_not_dvd.mp (hc.of_dvd_left hqA)) hqB
  have hnB : ¬q ∣ B := by
    intro hqB
    have hqAp : q ∣ A * p := (Nat.dvd_add_iff_left hqB).mpr hqdiv
    have hqp := (hq.dvd_mul.mp hqAp).resolve_left hnA
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    subst q
    exact (not_le_of_gt hpB) (Nat.le_of_dvd hB hqB)
  exact (hq.coprime_iff_not_dvd).2 fun h ↦ (hq.dvd_mul.mp h).elim hnA hnB

private lemma prime_square_mass_bound (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ S, (1 : ℝ) / (q ^ 2).totient ≤ 11 / 12 := by
  let K := S.sup id + 5
  have hK : 4 < K := by dsimp [K]; omega
  let f (n : ℕ) : ℝ := 1 / (n : ℝ)
  have h4 : 3 ∈ Finset.Ico 1 K := by simp [hK.trans' (by decide : 3 < 4)]
  have hnonneg (j : ℕ) (hj : j ∈ Finset.Ico 1 K) : 0 ≤ f j - f (j + 1) := by
    dsimp [f]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (mem_Ico.mp hj).1) (by simp))
  have hsub : S.image (· - 1) ⊆ (Finset.Ico 1 K).erase 3 := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hj
    have hqK : q ≤ S.sup id := Finset.le_sup (f := id) hq
    have hq2 := (hS q hq).two_le
    refine mem_erase.mpr ⟨?_, mem_Ico.mpr ⟨by omega, by dsimp [K]; omega⟩⟩
    intro he
    obtain rfl : q = 4 := by omega
    exact (by decide : ¬Nat.Prime 4) (hS 4 hq)
  calc
    _ = ∑ q ∈ S, (f (q - 1) - f (q - 1 + 1)) := by
      apply sum_congr rfl
      intro q hq
      have hp := hS q hq
      have hq1 : 1 ≤ q := hp.one_le
      have hz : (q : ℝ) - 1 ≠ 0 := by exact_mod_cast (Nat.sub_ne_zero_of_lt hp.one_lt)
      rw [Nat.totient_prime_pow_succ hp 1, pow_one, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one,
        Nat.sub_add_cancel hq1]
      simp only [f, Nat.cast_sub hq1, Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hz]
      ring
    _ = ∑ j ∈ S.image (· - 1), (f j - f (j + 1)) := by
      rw [Finset.sum_image]
      intro q hq r hr he
      have := (hS q hq).two_le
      have := (hS r hr).two_le
      change q - 1 = r - 1 at he
      omega
    _ ≤ ∑ j ∈ (Finset.Ico 1 K).erase 3, (f j - f (j + 1)) :=
      sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hnonneg j (mem_of_mem_erase hj)
    _ ≤ 11 / 12 := by
      have hs := sum_erase_add (Finset.Ico 1 K) (fun j ↦ f j - f (j + 1)) h4
      have htel : (∑ j ∈ Ico 1 K, (f j - f (j + 1))) = f 1 - f K := calc
        _ = -(∑ j ∈ Ico 1 K, (f (j + 1) - f j)) := by
          rw [← Finset.sum_neg_distrib]
          exact sum_congr rfl fun j _ ↦ (neg_sub _ _).symm
        _ = _ := by rw [Finset.sum_Ico_sub f (by omega : 1 ≤ K), neg_sub]
      rw [htel] at hs
      have hK0 : 0 ≤ f K := by dsimp [f]; positivity
      have hterm : f 3 - f (3 + 1) = 1 / 12 := by norm_num [f]
      rw [hterm, show f 1 = 1 by norm_num [f]] at hs
      linarith

-- The exact constant only needs to be independent of X and q.
private lemma normalized_prime_count_bound {C X q a : ℕ} (hC : 1 ≤ C) (hX : 2 ≤ X)
    (hq : q.Prime) (ha : a.Coprime (q ^ 2)) (hsize : q ^ 2 ≤ C * X) :
    (Nat.primeCountingMod X (q ^ 2) a : ℝ) * (Real.log X / X) ≤
      (8 * (2 * (C : ℝ) + 1)) / (q : ℝ) ^ (3 / 2 : ℝ) := by
  have hx : 0 < (X : ℝ) := by positivity
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq.one_le
  have hxlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hw : 0 ≤ Real.log X / (X : ℝ) := by positivity
  have hm : 0 < q ^ 2 := pow_pos hq.pos _
  have hmR : 0 < (q : ℝ) ^ 2 := by positivity
  have hcR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  by_cases hcut : q ^ 4 ≤ X
  · have hqX : q ^ 2 < X := lt_of_lt_of_le (pow_lt_pow_right₀ hq.one_lt (by decide)) hcut
    have hlog := Real.log_le_log (pow_pos hq0 4) (by exact_mod_cast hcut : (q : ℝ) ^ 4 ≤ X)
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    have hl : Real.log X / 2 ≤ Real.log ((X : ℝ) / (q ^ 2 : ℕ)) := by
      rw [Nat.cast_pow, Real.log_div hx.ne' hmR.ne', Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith
    have ht : (q : ℝ) ^ 2 / 2 ≤ ((q ^ 2).totient : ℝ) := by
      rw [Nat.totient_prime_pow_succ hq 1, pow_one, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one]
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hq2)]
    have ht0 : 0 < ((q ^ 2).totient : ℝ) := lt_of_lt_of_le (by positivity) ht
    have hpow : (q : ℝ) ^ (3 / 2 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    calc
      _ ≤ (2 * (X : ℝ) / ((q ^ 2).totient * Real.log ((X : ℝ) / (q ^ 2 : ℕ)))) *
          (Real.log X / X) :=
        mul_le_mul_of_nonneg_right (brun_titchmarsh X (q ^ 2) a ha hm hqX) hw
      _ ≤ (2 * (X : ℝ) / ((q ^ 2).totient * (Real.log X / 2))) * (Real.log X / X) := by
        gcongr
      _ = 4 / ((q ^ 2).totient : ℝ) := by
        field_simp
        norm_num
      _ ≤ 4 / ((q : ℝ) ^ 2 / 2) := by gcongr
      _ = 8 / (q : ℝ) ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        linarith
  · have hcard : Nat.primeCountingMod X (q ^ 2) a ≤ (X + 1) / q ^ 2 + 1 := by
      rw [Nat.primeCountingMod_eq_card_filter_range]
      have hsub : ((range (X + 1)).filter fun p ↦ p.Prime ∧ p ≡ a [MOD q ^ 2]) ⊆
          (range (X + 1)).filter fun p ↦ p ≡ a [MOD q ^ 2] := by
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
      refine (card_le_card hsub).trans ?_
      rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card (X + 1) hm a]
      split_ifs <;> omega
    have hdiv : (((X + 1) / q ^ 2 : ℕ) : ℝ) ≤ ((X : ℝ) + 1) / (q : ℝ) ^ 2 := by
      rw [← Nat.cast_pow, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      exact Nat.cast_div_le
    have hcardR : (Nat.primeCountingMod X (q ^ 2) a : ℝ) ≤ ((X : ℝ) + 1) / (q : ℝ) ^ 2 + 1 := by
      have hcast : (Nat.primeCountingMod X (q ^ 2) a : ℝ) ≤ (((X + 1) / q ^ 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard
      linarith only [hcast, hdiv]
    have hsizeR : (q : ℝ) ^ 2 ≤ (C : ℝ) * X := by exact_mod_cast hsize
    have hcard' : (Nat.primeCountingMod X (q ^ 2) a : ℝ) ≤ (2 * (C : ℝ) + 1) * X / (q : ℝ) ^ 2 := by
      refine hcardR.trans ((le_div_iff₀ hmR).2 ?_)
      rw [add_mul, div_mul_cancel₀ _ hmR.ne', one_mul]
      have hXC : (X : ℝ) ≤ (C : ℝ) * X := by nlinarith
      linarith [show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)]
    have hlog := Real.log_le_log hx (by exact_mod_cast (Nat.lt_of_not_ge hcut).le : (X : ℝ) ≤ (q : ℝ) ^ 4)
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    have hlq := Real.log_le_rpow_div hq0.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hl : Real.log X ≤ 8 * (q : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have heq : (q : ℝ) ^ 2 = (q : ℝ) ^ (3 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hq0]
      norm_num [Real.rpow_two]
    calc
      _ ≤ ((2 * (C : ℝ) + 1) * X / (q : ℝ) ^ 2) * (Real.log X / X) :=
        mul_le_mul_of_nonneg_right hcard' hw
      _ = (2 * (C : ℝ) + 1) * Real.log X / (q : ℝ) ^ 2 := by field_simp
      _ ≤ (2 * (C : ℝ) + 1) * (8 * (q : ℝ) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ 2 := by gcongr
      _ = _ := by rw [heq]; field_simp

/-- For positive coprime natural numbers `A` and `B`, infinitely many primes `p` have
squarefree `A * p + B`. -/
public theorem infinite_setOfPred_prime_and_squarefree_linear (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hc : A.Coprime B) : {p : ℕ | p.Prime ∧ Squarefree (A * p + B)}.Infinite := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro M
  by_contra hbad
  let N := max M B
  let C := A + B
  have hC : 1 ≤ C := (Nat.succ_le_of_lt hA).trans (Nat.le_add_right A B)
  let w (X : ℕ) : ℝ := Real.log X / X
  let eligible (q : ℕ) : Prop := q.Prime ∧ q.Coprime (A * B)
  let count (X q : ℕ) : ℝ := Nat.primeCountingMod X (q ^ 2) (badResidue A B q)
  let majorant (q : ℕ) : ℝ := (8 * (2 * (C : ℝ) + 1)) / (q : ℝ) ^ (3 / 2 : ℝ)
  have hm : Summable majorant := by
    simpa only [majorant, mul_one_div] using
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
        (8 * (2 * (C : ℝ) + 1))
  obtain ⟨S, hS⟩ := hm.vanishing (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48))
  let T := S.filter eligible
  have hsmallLim : Tendsto (fun X ↦ ∑ q ∈ T, count X q * w X) atTop
      (𝓝 (∑ q ∈ T, (1 : ℝ) / (q ^ 2).totient)) := by
    apply tendsto_finsetSum
    intro q hqT
    obtain ⟨hq, hcop⟩ := (mem_filter.mp hqT).2
    have hq2 : 2 ≤ q ^ 2 := by nlinarith [hq.two_le]
    simpa only [count, w, mul_div_assoc] using
      tendsto_primeCountingMod_mul_log_div (q ^ 2) (badResidue A B q) hq2 (badResidue_spec hq hcop).1
  have hsmall : ∀ᶠ X : ℕ in atTop, (∑ q ∈ T, count X q * w X) < 23 / 24 :=
    hsmallLim.eventually_lt_const (lt_of_le_of_lt
      (prime_square_mass_bound T fun q hq ↦ (mem_filter.mp hq).2.1) (by norm_num))
  have hwLim : Tendsto w atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have hodd : Tendsto (fun X ↦ (Nat.primeCountingMod X 2 1 : ℝ) * w X - (N + 1 : ℕ) * w X)
      atTop (𝓝 1) := by
    have ht := tendsto_primeCountingMod_mul_log_div 2 1 (by decide) (Nat.coprime_one_left 2)
    simpa [w, mul_div_assoc, show Nat.totient 2 = 1 by decide] using
      ht.sub (hwLim.const_mul ((N + 1 : ℕ) : ℝ))
  have hlargeOdd := hodd.eventually_const_lt (by norm_num : (47 / 48 : ℝ) < 1)
  obtain ⟨X, hX, hsmallX, hoddX⟩ := ((eventually_ge_atTop (2 : ℕ)).and (hsmall.and hlargeOdd)).exists
  have hw : 0 ≤ w X := div_nonneg (Real.log_natCast_nonneg X) (Nat.cast_nonneg _)
  let D := (range (C * X + 1)).filter fun q ↦ eligible q ∧ q ^ 2 ≤ C * X
  let excluded (q : ℕ) := X.primesLE.filter fun p ↦ q ^ 2 ∣ A * p + B
  have hcover : (X.primesLE.filter fun p ↦ p ≡ 1 [MOD 2]) ⊆ range (N + 1) ∪ D.biUnion excluded := by
    intro p hp
    obtain ⟨hpX, hpprime⟩ := mem_primesLE.mp (mem_filter.mp hp).1
    by_cases hpN : p ≤ N
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · have hpM : M < p := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge hpN)
      have hpB : B < p := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hpN)
      have hnonsq : ¬Squarefree (A * p + B) := fun hs ↦ hbad ⟨p, ⟨hpprime, hs⟩, hpM⟩
      rw [Nat.squarefree_iff_prime_squarefree] at hnonsq
      push Not at hnonsq
      obtain ⟨q, hq, hdiv⟩ := hnonsq
      rw [← pow_two] at hdiv
      have hAX : A * p + B ≤ C * X := by
        dsimp [C]
        rw [add_mul]
        exact add_le_add (Nat.mul_le_mul_left A hpX) (Nat.le_mul_of_pos_right _ (by omega))
      have hpos : 0 < A * p + B := by omega
      have hqsize := (Nat.le_of_dvd hpos hdiv).trans hAX
      have hqle := (Nat.le_of_dvd hpos ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hdiv)).trans hAX
      exact mem_union_right _ (mem_biUnion.mpr ⟨q, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hqle), ⟨hq, square_divisor_coprime hB hc hpprime hpB hq hdiv⟩,
          hqsize⟩, mem_filter.mpr ⟨(mem_filter.mp hp).1, hdiv⟩⟩)
  have hcount : Nat.primeCountingMod X 2 1 ≤ N + 1 + ∑ q ∈ D, (excluded q).card := by
    exact (card_le_card hcover).trans ((card_union_le _ _).trans
      (by rw [card_range]; exact Nat.add_le_add_left card_biUnion_le _))
  have hmain : (Nat.primeCountingMod X 2 1 : ℝ) * w X - (N + 1 : ℕ) * w X ≤
      ∑ q ∈ D, count X q * w X := by
    have hcountR : (Nat.primeCountingMod X 2 1 : ℝ) ≤ (N + 1 : ℕ) + ∑ q ∈ D, ((excluded q).card : ℝ) := by
      exact_mod_cast hcount
    have h := mul_le_mul_of_nonneg_right hcountR hw
    rw [add_mul, sum_mul] at h
    refine (sub_le_iff_le_add.mpr (by rwa [add_comm])).trans (sum_le_sum fun q hqD ↦ ?_)
    obtain ⟨hq, hcop⟩ := (mem_filter.mp hqD).2.1
    have he : excluded q = X.primesLE.filter fun p ↦ p ≡ badResidue A B q [MOD q ^ 2] := by
      simp only [excluded, (badResidue_spec hq hcop).2]
    simp only [he, count, Nat.primeCountingMod, le_refl]
  have hs : ∑ q ∈ D.filter (· ∈ S), count X q * w X ≤ ∑ q ∈ T, count X q * w X := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hw)
    intro q hq
    obtain ⟨hqD, hqS⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqS, (mem_filter.mp hqD).2.1⟩
  have ht : ∑ q ∈ D.filter (· ∉ S), count X q * w X < 1 / 48 := by
    refine lt_of_le_of_lt (sum_le_sum fun q hq ↦ ?_) (hS _ ?_)
    · obtain ⟨⟨hq, hcop⟩, hqsize⟩ := (mem_filter.mp (mem_filter.mp hq).1).2
      exact normalized_prime_count_bound hC hX hq (badResidue_spec hq hcop).1 hqsize
    · exact disjoint_left.mpr fun q hq ↦ (mem_filter.mp hq).2
  rw [← sum_filter_add_sum_filter_not D (· ∈ S)] at hmain
  linarith

end Nat
