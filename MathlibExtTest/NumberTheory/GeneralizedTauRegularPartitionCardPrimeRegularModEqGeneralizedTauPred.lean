/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.Partition.Counting
import MathlibExt.Combinatorics.Enumerative.PentagonalExpand
import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred

namespace MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred

open MetaMathlibExt

-- At `p = 2`, `n = 1`: the only partition of `1` is `2`-regular, so `τ_1(2)` is odd.
example : generalizedTau 1 2 ≡ 1 [ZMOD 2] := by
  have hcard : (Nat.Partition.restricted 1 (¬ 2 ∣ ·)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨default, ?_⟩
    ext x
    simp [Nat.Partition.restricted, Subsingleton.elim x default]
  have h := card_prime_regular_modEq_generalizedTau_pred 2 (by decide) 1
  rw [hcard] at h
  simpa using h.symm

open PowerSeries

private def pairOfOnes : Nat.Partition 2 :=
  ⟨{1, 1}, by simp, by decide⟩

-- The two distinct partitions exhaust the fintype: there are only two compositions of 2.
private theorem partitions_two :
    (Finset.univ : Finset (Nat.Partition 2)) = {Nat.Partition.indiscrete 2, pairOfOnes} := by
  apply Finset.eq_of_superset_of_card_ge (Finset.subset_univ _)
  have hcard := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := 2))
  rw [composition_card] at hcard
  rw [Finset.card_pair_eq_two_iff.mpr (by decide)]
  exact hcard

-- Both sides are exactly one for the empty partition, without the congruence theorem.
example : (Nat.Partition.restricted 0 (¬ 8 ∣ ·)).card = 1 ∧ generalizedTau 7 1 = 1 :=
  ⟨by decide, generalizedTau_one 7⟩

-- At `s = 1`, the part `2` is excluded, leaving the partition `1 + 1`.
example : (Nat.Partition.restricted 2 (¬ 2 ∣ ·)).card = 1 ∧ generalizedTau 1 3 = -1 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.Partition.restricted, partitions_two]
    decide
  change generalizedTau ((1 : ℕ) : ℤ) (2 + 1) = -1
  rw [generalizedTau_natCast, coeff_succ_X_mul, pow_one]
  simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-1)

-- At `s = 2`, both `2` and `1 + 1` are allowed, and the cubic coefficient is even.
example : (Nat.Partition.restricted 2 (¬ 4 ∣ ·)).card = 2 ∧ generalizedTau 3 3 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.Partition.restricted, partitions_two]
    decide
  change generalizedTau ((3 : ℕ) : ℤ) (2 + 1) = 0
  have h₁ : coeff 1 (pentagonalSeries ℤ) = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
  have h₂ : coeff 2 (pentagonalSeries ℤ) = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-1)
  have ha₁ : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have ha₂ : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [generalizedTau_natCast, coeff_succ_X_mul, show (3 : ℕ) = 2 + 1 by rfl, pow_succ,
    coeff_mul, ha₂, pow_two]
  norm_num [coeff_mul, ha₁, ha₂, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_pentagonalSeries_int, h₁, h₂]

-- API client at the first index where four-regularity excludes a part.
example : ((Nat.Partition.restricted 4 (¬ 4 ∣ ·)).card : ℤ) ≡ generalizedTau 3 5 [ZMOD 2] :=
  card_two_pow_regular_modEq_generalizedTau 2 (by decide) 4

-- Independent check at n = 1: the only partition is {1}, and the linear term of E^24 is -24.
example : generalizedTau 24 2 ≡ ((Nat.Partition.restricted 1 (¬ 25 ∣ ·)).card : ℤ) [ZMOD 5] := by
  have hcard : (Nat.Partition.restricted 1 (¬ 25 ∣ ·)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨default, ?_⟩
    ext x
    simp [Nat.Partition.restricted, Subsingleton.elim x default]
  have hEuler : coeff 1 (pentagonalSeries ℤ) = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
  have htau : generalizedTau 24 2 = -24 := by
    change generalizedTau ((24 : ℕ) : ℤ) (1 + 1) = -24
    rw [generalizedTau_natCast, coeff_succ_X_mul, coeff_one_pow, hEuler,
      constantCoeff_pentagonalSeries_int]
    norm_num
  rw [htau, hcard]
  decide

-- Client of the congruence at the first index at which 25-regularity excludes a part.
example : generalizedTau 24 26 ≡ ((Nat.Partition.restricted 25 (¬ 25 ∣ ·)).card : ℤ) [ZMOD 5] :=
  ramanujanTau_succ_modEq_twentyfive_regular 25 (by decide)

-- Check the unrestricted counts by the partition recurrence, not the tau congruence.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem partition_card_twentyfive : Fintype.card (Nat.Partition 25) = 1958 := by
  let p : List ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297,
    385, 490, 627, 792, 1002, 1255, 1575, 1958]
  have hp (n : ℕ) (hn : n ≤ 25) : Fintype.card (Nat.Partition n) = p[n]?.getD 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hzero : n = 0
      · subst n
        exact Fintype.card_unique
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hzero)
      rw [Nat.Partition.mul_card_eq_sum]
      calc
        _ = ∑ v ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / v), v * (p[n - k * v]?.getD 0) := by
          refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun k hk => ?_
          have hv0 : 0 < v := (Finset.mem_Icc.mp hv).1
          have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
          rw [ih _ (by have := Nat.mul_pos hk0 hv0; omega) (by omega)]
        _ = _ := by interval_cases n <;> decide +kernel
  exact hp 25 (by decide)

private theorem regular_card_twentyfive : (Nat.Partition.restricted 25 (¬ 25 ∣ ·)).card = 1957 := by
  have hind : (Nat.Partition.indiscrete 25).parts = {25} := Nat.Partition.indiscrete_parts (by decide)
  have hsingle {p : Nat.Partition 25} (h : 25 ∈ p.parts) : p = Nat.Partition.indiscrete 25 := by
    obtain ⟨u, hu⟩ := exists_add_of_le (Multiset.singleton_le.mpr h)
    have hsum := p.parts_sum
    rw [hu, Multiset.sum_add, Multiset.sum_singleton] at hsum
    have hu0 : u = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro k hk
      have hkp : k ∈ p.parts := by rw [hu]; exact Multiset.mem_add.mpr (Or.inr hk)
      have hk0 := Multiset.sum_eq_zero_iff.mp (show u.sum = 0 by omega) k hk
      exact (Nat.ne_of_gt (p.parts_pos hkp)) hk0
    exact Nat.Partition.ext (by rw [hu, hu0, add_zero, hind])
  have hset : Nat.Partition.restricted 25 (¬ 25 ∣ ·) =
      Finset.univ.erase (Nat.Partition.indiscrete 25) := by
    ext p
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro hp rfl
      exact hp 25 (by simp) dvd_rfl
    · intro hp m hm hd
      have hle := Nat.Partition.le_of_mem_parts hm
      have hpos := p.parts_pos hm
      have hme : m = 25 := by omega
      subst m
      exact hp (hsingle hm)
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, partition_card_twentyfive]

-- Exact coefficient of degree 25 in Euler’s series to the 24th power.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tau_twenty_six : generalizedTau 24 26 = 13865712 := by
  let E := pentagonalSeries ℤ
  let c (xs : List ℤ) (i : ℕ) := xs[i]?.getD 0
  have hmul (a b output : List ℤ) (f g : ℤ⟦X⟧)
      (hf : ∀ i ≤ 25, coeff i f = c a i) (hg : ∀ i ≤ 25, coeff i g = c b i)
      (h : ∀ i ≤ 25, (∑ j ∈ Finset.range (i + 1), c a j * c b (i - j)) = c output i)
      (i : ℕ) (hi : i ≤ 25) : coeff i (f * g) = c output i := by
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x f * coeff y g), ← h i hi]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hf _ (by omega), hg _ (by omega)]
  let e : List ℤ := [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  have hE (i : ℕ) (hi : i ≤ 25) : coeff i E = c e i := by
    rw [show E = expand 1 one_ne_zero E by rw [expand_one_apply],
      coeff_expand_pentagonalSeries 1 one_ne_zero hi]
    simp only [one_mul, Int.Icc_eq_finset_map, Finset.sum_map, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply, pentagonal_def]
    interval_cases i <;> decide +kernel
  let e2 : List ℤ := [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0, 0, -2, -2, 0, 0, -2, -1, 0]
  have h2 : ∀ i ≤ 25, coeff i (E ^ 2) = c e2 i := by
    rw [pow_two]
    refine hmul e e e2 E E hE hE ?_
    intro i hi
    interval_cases i <;> decide +kernel
  -- Repeatedly square, checking each coefficient by finite convolution.
  let e4 : List ℤ := [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14, 20,
    2, 0, -11, 20, -32, -16, 0, -4]
  have h4 : ∀ i ≤ 25, coeff i (E ^ 4) = c e4 i := by
    rw [show E ^ 4 = E ^ 2 * E ^ 2 by rw [← pow_add]]
    refine hmul e2 e2 e4 (E ^ 2) (E ^ 2) h2 h2 ?_
    intro i hi
    interval_cases i <;> decide +kernel
  let e8 : List ℤ := [1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520, 0, 57,
    560, 0, 0, 182, -512, -880, 0, 1190, -448]
  have h8 : ∀ i ≤ 25, coeff i (E ^ 8) = c e8 i := by
    rw [show E ^ 8 = E ^ 4 * E ^ 4 by rw [← pow_add]]
    refine hmul e4 e4 e8 (E ^ 4) (E ^ 4) h4 h4 ?_
    intro i hi
    interval_cases i <;> decide +kernel
  let e16 : List ℤ := [1, -16, 104, -320, 260, 1248, -3712, 1664, 6890, -7280, -5568, -4160,
    33176, 4640, -74240, 29824, 14035, 54288, 27040, -142720, 1508, -110240, 289536, 222720,
    -380770, -83200]
  have h16 : ∀ i ≤ 25, coeff i (E ^ 16) = c e16 i := by
    rw [show E ^ 16 = E ^ 8 * E ^ 8 by rw [← pow_add]]
    refine hmul e8 e8 e16 (E ^ 8) (E ^ 8) h8 h8 ?_
    intro i hi
    interval_cases i <;> decide +kernel
  change generalizedTau ((24 : ℕ) : ℤ) (25 + 1) = 13865712
  rw [generalizedTau_natCast, coeff_succ_X_mul]
  change coeff 25 (E ^ 24) = 13865712
  rw [show E ^ 24 = E ^ 16 * E ^ 8 by rw [← pow_add], coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (E ^ 16) * coeff j (E ^ 8))]
  have hfinal : (∑ j ∈ Finset.range 26, coeff j (E ^ 16) * coeff (25 - j) (E ^ 8)) =
      ∑ j ∈ Finset.range 26, c e16 j * c e8 (25 - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [h16 _ (by omega), h8 _ (by omega)]
  rw [hfinal]
  decide +kernel

-- At n = 25, excluding the single-part partition changes the residue from 3 to 2.
example : generalizedTau 24 26 ≡ ((Nat.Partition.restricted 25 (¬ 25 ∣ ·)).card : ℤ) [ZMOD 5] := by
  rw [tau_twenty_six, regular_card_twentyfive]
  decide

end MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred
