/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightExistsHeightFunctionWithProfile
import MathlibExt.Analysis.Series.StolzCesaro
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
open scoped Topology

-- The cumulative profile with two primes at each height is asymptotic to `2 * k`.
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

-- The block formula for two primes per height gives the exact numerator at index `i`.
private lemma two_primes_per_height_nth_prime (i : ℕ) :
    canonicalSeqHeight (fun _ => 2) (Nat.nth Nat.Prime i) = i / 2 + 1 := by
  have hi := Nat.primeCounting'_nth_eq i
  change Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i at hi
  rw [canonicalSeqHeight_apply_prime _ (Nat.prime_nth_prime i), hi,
    seqHeightIndex_const (by decide : 0 < (2 : ℕ))]
  omega

private lemma two_primes_per_height_ratio :
    Tendsto (fun i : ℕ => (↑(i / 2 + 1 : ℕ) : ℝ) / i) atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun i : ℕ => (1 / 2 : ℝ) + (i : ℝ)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [Function.comp_apply, add_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (tendsto_inv_atTop_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
    have h : (i : ℝ) ≤ 2 * ↑(i / 2 + 1 : ℕ) := by exact_mod_cast (by omega : i ≤ 2 * (i / 2 + 1))
    exact (le_div_iff₀ (Nat.cast_pos.mpr hi)).mpr (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
    have h : (2 : ℝ) * ↑(i / 2 + 1 : ℕ) ≤ i + 2 := by
      exact_mod_cast (by omega : 2 * (i / 2 + 1) ≤ i + 2)
    calc
      _ ≤ ((i : ℝ) / 2 + 1) / i := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg i)
      _ = 1 / 2 + (i : ℝ)⁻¹ := by field_simp [(Nat.cast_pos.mpr hi : (0 : ℝ) < i).ne']

-- Apply Stolz–Cesàro directly to the concrete partial sums. Shifting the log's argument
-- makes the comparison denominator increasing even at the first few indices.
example :
    (fun x : ℝ => ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime,
      (canonicalSeqHeight (fun _ => 2) p : ℝ) / p) ~[atTop]
      (fun x : ℝ => (1 / 2 : ℝ) *
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log (Nat.primeCounting ⌊x⌋₊))) := by
  let p := Nat.nth Nat.Prime
  let A (m : ℕ) := ∑ i ∈ range m, (↑(i / 2 + 1 : ℕ) : ℝ) / p i
  let L (m : ℕ) := Real.log ((m : ℝ) + Real.exp 2)
  let D (m : ℕ) := (m : ℝ) / L m
  let E (m : ℕ) := (m : ℝ) * (L (m + 1) - L m) / L m
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL (m : ℕ) : 2 ≤ L m := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have hpos (m : ℕ) : 0 < L m := (by norm_num : (0 : ℝ) < 2).trans_le (hL m)
  have hlog (c : ℝ) : (fun m : ℕ => Real.log ((m : ℝ) + c)) ~[atTop]
      (fun m : ℕ => Real.log m) :=
    (IsEquivalent.refl.add_const_of_norm_tendsto_atTop (c := c)
      (tendsto_norm_atTop_atTop.comp ht)).log ht
  have hD : D ~[atTop] (fun m : ℕ => (m : ℝ) / Real.log m) :=
    IsEquivalent.refl.div (hlog (Real.exp 2))
  have hL_top : Tendsto L atTop atTop :=
    (hlog (Real.exp 2)).symm.tendsto_atTop (Real.tendsto_log_atTop.comp ht)
  have hbound (m : ℕ) : 0 ≤ E m ∧ E m ≤ (L m)⁻¹ := by
    let z : ℝ := m + Real.exp 2
    have hz : 0 < z := by dsimp [z]; positivity
    have hdiff : L (m + 1) - L m = Real.log ((z + 1) / z) := by
      rw [Real.log_div (by positivity) hz.ne']
      simp only [L, z, Nat.cast_add, Nat.cast_one, add_right_comm]
    have hone : 1 ≤ (z + 1) / z := (le_div_iff₀ hz).mpr (by linarith)
    have hle : (m : ℝ) * (L (m + 1) - L m) ≤ 1 := by
      rw [hdiff]
      calc
        _ ≤ (m : ℝ) * ((z + 1) / z - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (by positivity)) (Nat.cast_nonneg _)
        _ = (m : ℝ) / z := by field_simp [hz.ne']; ring
        _ ≤ 1 := (div_le_one hz).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)
    exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hdiff ▸ Real.log_nonneg hone)) (hpos m).le,
      by simpa only [E, one_div] using div_le_div_of_nonneg_right hle (hpos m).le⟩
  have hinc (m : ℕ) : (D (m + 1) - D m) * L (m + 1) = 1 - E m := by
    dsimp only [D, E]
    rw [Nat.cast_add_one]
    field_simp [(hpos m).ne', (hpos (m + 1)).ne']
    ring
  have hmono : StrictMono D := strictMono_nat_of_lt_succ fun m => by
    have he : E m ≤ 1 / 2 := (hbound m).2.trans
      (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) (hL m))
    have hp : 0 < (D (m + 1) - D m) * L (m + 1) := by rw [hinc]; linarith
    exact sub_pos.mp (pos_of_mul_pos_left hp (hpos _).le)
  have hE : Tendsto E atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_inv_atTop_zero.comp hL_top)
    (.of_forall fun m => (hbound m).1) (.of_forall fun m => (hbound m).2)
  have hdl : Tendsto (fun m => (D (m + 1) - D m) * L (m + 1)) atTop (𝓝 1) := by
    simp_rw [hinc]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
  have hp : Tendsto (fun i : ℕ => (i : ℝ) * Real.log i / (p i : ℝ)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (.of_forall fun i =>
      (Nat.cast_pos.mpr (Nat.prime_nth_prime i).pos : (0 : ℝ) < p i).ne')).mp
      nth_prime_isEquivalent_mul_log.symm
  have hshift : Tendsto (fun i : ℕ => L (i + 1) / Real.log i) atTop (𝓝 1) := by
    have he : (fun i : ℕ => L (i + 1)) ~[atTop] (fun i : ℕ => Real.log i) :=
      (hlog (1 + Real.exp 2)).congr_left (.of_forall fun i => by
        simp only [L, Nat.cast_add_one, add_assoc])
    refine (isEquivalent_iff_tendsto_one ?_).mp he
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with i hi
    exact (Real.log_pos (Nat.one_lt_cast.mpr hi)).ne'
  have hnum : Tendsto (fun i : ℕ => (A (i + 1) - A i) * L (i + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (two_primes_per_height_ratio.mul hp).mul hshift
    simp only [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with i hi
    simp only [A, sum_range_succ, add_sub_cancel_left]
    have hi₀ : (0 : ℝ) < i := Nat.cast_pos.mpr (zero_lt_one.trans hi)
    have hl : 0 < Real.log (i : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hi)
    have hp₀ : (0 : ℝ) < p i := Nat.cast_pos.mpr (Nat.prime_nth_prime i).pos
    field_simp [hi₀.ne', hl.ne', hp₀.ne']
  have hdiv : Tendsto (fun m : ℕ => (m : ℝ) / Real.log m) atTop atTop := by
    exact ((Real.tendsto_rpow_div_mul_log_atTop (β := 1) one_pos).comp ht).congr fun m => by
      simp only [Function.comp_apply, Real.rpow_one, one_mul]
  have hlimit : Tendsto (fun m => A m / D m) atTop (𝓝 (1 / 2 : ℝ)) := by
    refine stolz_cesaro hmono (hD.symm.tendsto_atTop hdiv) ?_
    have h := hnum.div hdl one_ne_zero
    simp only [div_one] at h
    exact h.congr fun i => mul_div_mul_right _ _ (hpos (i + 1)).ne'
  have he : A ~[atTop] (fun m : ℕ => (1 / 2 : ℝ) * ((m : ℝ) / Real.log m)) := by
    have hs : A ~[atTop] (fun m : ℕ => (1 / 2 : ℝ) * D m) := by
      apply isEquivalent_of_tendsto_one
      have h := hlimit.div_const (1 / 2)
      norm_num only [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h
      refine h.congr fun m => ?_
      change A m / D m / (1 / 2) = A m / ((1 / 2) * D m)
      rw [div_div, mul_comm (D m)]
    exact hs.trans (IsEquivalent.refl.mul hD)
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
  refine (he.comp_tendsto hf).congr_left (.of_forall fun x => ?_)
  change A (Nat.primeCounting ⌊x⌋₊) =
    ∑ q ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (canonicalSeqHeight (fun _ => 2) q : ℝ) / q
  dsimp only [A]
  rw [hprime_finset, sum_image (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn]
  exact sum_congr rfl fun i _ => by rw [show p i = Nat.nth Nat.Prime i from rfl,
    two_primes_per_height_nth_prime]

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
