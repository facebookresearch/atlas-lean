/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
import MathlibExt.NumberTheory.BalLogarithmicIntegralSum
import MathlibExt.NumberTheory.PrimeCounting.PrimePrimeRatio
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Tests for realizing a prescribed profile
-/

namespace MathlibExtTest.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile

open MetaMathlibExt

-- The constant-one profile puts exactly one prime at heights one and two.
example : ∃ H : ℕ → ℕ, IsHeightFunction H ∧
    {p : ℕ | p.Prime ∧ H p = 1}.ncard = 1 ∧ {p : ℕ | p.Prime ∧ H p = 2}.ncard = 1 := by
  have hinf : {k : ℕ | 1 ≤ k ∧ (fun _ : ℕ => 1) k ≠ 0}.Infinite := by
    have hset : {k : ℕ | 1 ≤ k ∧ (fun _ : ℕ => 1) k ≠ 0} = Set.Ici 1 := by
      ext k
      simp
    rw [hset]
    exact Set.Ici_infinite 1
  obtain ⟨H, hH, hprof⟩ := exists_heightFunction_with_profile (fun _ => 1) hinf
  exact ⟨H, hH, hprof 1 le_rfl, hprof 2 (by decide)⟩

-- The predecessor profile has no prime at height one and two primes at height three.
example : ∃ H : ℕ → ℕ, IsHeightFunction H ∧
    {p : ℕ | p.Prime ∧ H p = 1}.ncard = 0 ∧ {p : ℕ | p.Prime ∧ H p = 3}.ncard = 2 := by
  have hinf : {k : ℕ | 1 ≤ k ∧ (fun k : ℕ => k - 1) k ≠ 0}.Infinite := by
    have hset : {k : ℕ | 1 ≤ k ∧ (fun k : ℕ => k - 1) k ≠ 0} = Set.Ici 2 := by
      ext k
      simp only [Set.mem_Ici]
      constructor
      · rintro ⟨h1, hne⟩
        simp only [ne_eq] at hne
        omega
      · intro h2
        refine ⟨by omega, ?_⟩
        simp only [ne_eq]
        omega
    rw [hset]
    exact Set.Ici_infinite 2
  obtain ⟨H, hH, hprof⟩ := exists_heightFunction_with_profile (fun k => k - 1) hinf
  have h1 : {p : ℕ | p.Prime ∧ H p = 1}.ncard = 0 := hprof 1 le_rfl
  have h3 : {p : ℕ | p.Prime ∧ H p = 3}.ncard = 2 := hprof 3 (by decide)
  exact ⟨H, hH, h1, h3⟩

open Asymptotics Filter Finset

-- Two primes per height give a non-unit coefficient. Derive it without the harmonic theorem,
-- indexing the primes from zero and applying the logarithmic sum with exponent one.
private lemma two_primes_per_height_cumulative :
    (fun k : ℕ => (profilePartialSum (fun _ => 2) k : ℝ)) ~[atTop]
      (fun k : ℕ => 2 * (k : ℝ)) := by
  let c : ℝ := profilePartialSum (fun _ => 2) 0
  have h (k : ℕ) : profilePartialSum (fun _ => 2) k = 2 * k + profilePartialSum (fun _ => 2) 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [profilePartialSum_succ, ih]; omega
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun k : ℕ => ‖(2 * (k : ℝ))‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (ht.const_mul_atTop (by norm_num))
  refine (IsEquivalent.refl.add_const_of_norm_tendsto_atTop (c := c) hn).congr_left ?_
  exact .of_forall fun k => by simp only [h k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, c]

example :
    (fun x : ℝ => ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 2) p : ℝ) / p) ~[atTop]
      (fun x : ℝ => (1 / 2 : ℝ) *
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log (Nat.primeCounting ⌊x⌋₊))) := by
  let p := Nat.nth Nat.Prime
  let a (i : ℕ) := (canonicalSeqHeight (fun _ => 2) (p i) : ℝ) / p i
  let b (i : ℕ) := (1 / 2 : ℝ) * (Real.log ((i : ℝ) + 1))⁻¹
  let c (m : ℕ) := (1 / 2 : ℝ) * ((m : ℝ) / Real.log m)
  have ht : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hshift : (fun i : ℕ => (i : ℝ) + 1) ~[atTop] (fun i : ℕ => (i : ℝ)) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop (tendsto_norm_atTop_atTop.comp ht)
  have hprime : (fun i : ℕ => (p i : ℝ)) ~[atTop] (fun i : ℕ => (i : ℝ) * Real.log (i + 1)) :=
    nth_prime_isEquivalent_mul_log.trans (IsEquivalent.refl.mul (hshift.log ht).symm)
  have hi : (fun i : ℕ => (seqHeightIndex (fun _ => 2) i : ℝ)) ~[atTop]
      (fun i : ℕ => (i : ℝ) / 2) := by
    have h := seqHeightIndex_isEquivalent (π := fun _ => 2) (C := 2) (α := 1)
      (by norm_num) one_pos (by simpa only [Real.rpow_one] using two_primes_per_height_cumulative)
    simpa only [div_one, Real.rpow_one] using h.1
  have hheight : (fun i : ℕ => (canonicalSeqHeight (fun _ => 2) (p i) : ℝ)) ~[atTop]
      (fun i : ℕ => (1 / 2 : ℝ) * i) := by
    have htwo : (fun _ : ℕ => (1 / 2 : ℝ)) ~[atTop] (fun _ : ℕ => (1 / 2 : ℝ)) := .refl
    have he : (fun i : ℕ => (seqHeightIndex (fun _ => 2) (i + 1) : ℝ)) ~[atTop]
        (fun i : ℕ => (1 / 2 : ℝ) * ((i : ℝ) + 1)) := by
      refine (hi.comp_tendsto (tendsto_add_atTop_nat 1)).congr_right (.of_forall fun i => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact (he.trans (htwo.mul hshift)).congr_left (.of_forall fun i => by
      have hi := Nat.primeCounting'_nth_eq i
      change Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i at hi
      simp only [p, canonicalSeqHeight_apply_prime _ (Nat.prime_nth_prime i), hi])
  have hab : a ~[atTop] b := by
    refine (hheight.div hprime).congr_right ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with i h
    have hi₁ : (1 : ℝ) < i := Nat.one_lt_cast.mpr h
    have hi₀ : (0 : ℝ) < i := zero_lt_one.trans hi₁
    have hl : 0 < Real.log ((i : ℝ) + 1) := Real.log_pos (by linarith)
    change (1 / 2 : ℝ) * i / (i * Real.log (i + 1)) = b i
    simp only [b]
    field_simp [hi₀.ne', hl.ne']
  have hsum : (fun m : ℕ => ∑ i ∈ range m, b i) ~[atTop] c := by
    have h : (fun _ : ℕ => (1 / 2 : ℝ)) ~[atTop] (fun _ : ℕ => (1 / 2 : ℝ)) := .refl
    refine ((h.mul (sum_rpow_div_log_isEquivalent (β := 1) one_pos)).congr_left ?_).congr_right ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hI : Icc 1 m = insert 1 (Icc 2 m) := by
        simpa only [Nat.reduceAdd] using (insert_Icc_add_one_left_eq_Icc hm).symm
      have hreindex : (∑ i ∈ range m, (Real.log ((i : ℝ) + 1))⁻¹) =
          ∑ j ∈ Icc 1 m, 1 / Real.log (j : ℝ) := by
        rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact sum_congr rfl fun i _ => by simp [Nat.cast_add, add_comm 1, one_div]
      rw [hI, sum_insert (by simp : 1 ∉ Icc 2 m), Nat.cast_one, Real.log_one, div_zero,
        zero_add] at hreindex
      simp only [Pi.mul_apply, sub_self, Real.rpow_zero, ← mul_sum, b, hreindex]
    · exact .of_forall fun m => by simp [c, Real.rpow_one]
  have hc : Tendsto c atTop atTop := by
    have h := (Real.tendsto_rpow_div_mul_log_atTop (β := 1) one_pos).comp ht
    simpa only [Function.comp_apply, c, Real.rpow_one, one_mul] using
      h.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  have hnonneg : 0 ≤ b := by
    intro i
    have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.log_nonneg hi))
  have hs : (fun m : ℕ => ∑ i ∈ range m, a i) ~[atTop] c := by
    refine IsEquivalent.trans ?_ hsum
    change (fun m => (∑ i ∈ range m, a i) - ∑ i ∈ range m, b i) =o[atTop] _
    simpa only [sum_sub_distrib, Pi.sub_apply] using
      hab.isLittleO.sum_range hnonneg (hsum.symm.tendsto_atTop hc)
  have hprime_finset (n : ℕ) : (Iic n).filter Nat.Prime = (range n.primeCounting).image p := by
    ext q
    simp only [mem_filter, mem_Iic, mem_image, mem_range]
    constructor
    · intro ⟨hn, hq⟩
      refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hq⟩
      have hlt : q < n + 1 := by omega
      exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (by rwa [Nat.nth_count hq])
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hi), Nat.prime_nth_prime i⟩
  have hf : Tendsto (fun x : ℝ => Nat.primeCounting ⌊x⌋₊) atTop atTop :=
    Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop
  refine (hs.comp_tendsto hf).congr_left (.of_forall fun x => ?_)
  change (∑ i ∈ range (Nat.primeCounting ⌊x⌋₊), a i) =
    ∑ q ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (canonicalSeqHeight (fun _ => 2) q : ℝ) / q
  rw [hprime_finset, sum_image (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn]


-- The first three prime heights are 1, 2 and 3, and the cutoff includes 5 itself.
example :
    (∑ p ∈ (Finset.Iic ⌊(↑(5 : ℕ) : ℝ)⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 1) p : ℝ) / p) = 53 / 30 := by
  rw [Nat.floor_natCast]
  have hs : (Finset.Iic 5).filter Nat.Prime = {2, 3, 5} := by decide
  have h₂ : canonicalSeqHeight (fun _ => 1) 2 = 1 := by
    rw [canonicalSeqHeight_apply_prime _ Nat.prime_two, seqHeightIndex_const_one]
    decide
  have h₃ : canonicalSeqHeight (fun _ => 1) 3 = 2 := by
    rw [canonicalSeqHeight_apply_prime _ Nat.prime_three, seqHeightIndex_const_one]
    decide
  have h₅ : canonicalSeqHeight (fun _ => 1) 5 = 3 := by
    rw [canonicalSeqHeight_apply_prime _ Nat.prime_five, seqHeightIndex_const_one]
    decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h₂, h₃, h₅]
  norm_num

-- Independently recover the real-cutoff order of growth for the partition profile.
example :
    (fun x : ℝ => ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 1) p : ℝ) / p) =Θ[atTop]
      (fun x : ℝ => x ^ (1 / (1 : ℝ)) / Real.log x ^ (1 + 1 / (1 : ℝ))) := by
  norm_num [Real.rpow_one, Real.rpow_two] at *
  exact canonicalSeq_partitionProfile_growth.1

-- The public theorem gives the same half coefficient, not just the same order of growth.
example :
    (fun x : ℝ => ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 2) p : ℝ) / p) ~[atTop]
      (fun x : ℝ => (1 / 2 : ℝ) *
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log (Nat.primeCounting ⌊x⌋₊))) := by
  have h := canonicalSeq_primeHarmonicSum (π := fun _ => 2) (C := 2) (α := 1)
    (by norm_num) one_pos (by simpa only [Real.rpow_one] using two_primes_per_height_cumulative)
  simpa only [div_one, Real.rpow_one] using h.1

end MathlibExtTest.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
