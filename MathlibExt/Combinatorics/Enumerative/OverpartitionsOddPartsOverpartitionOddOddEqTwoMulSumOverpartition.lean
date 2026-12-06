/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Overpartitions of odd numbers into odd parts

The square recurrence and the reciprocal theta identity give the odd coefficients of
`overpartitionOddPartsSeries` as a convolution with unrestricted overpartition counts.
For every natural number `n`, the resulting shifts are `2 * k * (k + 1) ≤ n`.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 9.
-/

namespace MetaMathlibExt

open PowerSeries

private noncomputable abbrev signedTheta := rescale (-1 : ℤ) squareThetaSeries

private lemma coeff_signedTheta_square (k : ℕ) (hk : 0 < k) :
    coeff (k ^ 2) signedTheta = 2 * (-1 : ℤ) ^ k := by
  have hk₂ : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
  have hm : k ^ 2 ∈ (Finset.Icc 1 (k ^ 2)).image (fun m => m ^ 2) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk₂⟩, rfl⟩
  rw [coeff_rescale, coeff_squareThetaSeries, ite_eq_right (by positivity), ite_eq_left hm]
  have hs : (-1 : ℤ) ^ (k ^ 2) = (-1 : ℤ) ^ k := by
    rcases Nat.even_or_odd k with h | h
    · simp [h.neg_one_pow, pow_two, pow_mul]
    · simp [pow_two, pow_mul, h.neg_one_pow]
  rw [hs, mul_comm]

private lemma coeff_signedTheta_mul (F : ℤ⟦X⟧) (n : ℕ) :
    coeff n (signedTheta * F) = coeff n F +
      2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 ≤ n),
        (-1 : ℤ) ^ k * coeff (n - k ^ 2) F := by
  classical
  let S := (Finset.Icc 1 n).filter fun k => k ^ 2 ≤ n
  let degrees := S.image (fun k => k ^ 2)
  have hsub : insert 0 degrees ⊆ Finset.range (n + 1) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  have hzero : 0 ∉ degrees := by
    intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    simp_all
  have hinj : Set.InjOn (fun k : ℕ => k ^ 2) S :=
    fun _ _ _ _ h => Nat.pow_left_injective (by decide) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_subset hsub fun i hi hiS => by
    have hi₀ : i ≠ 0 := fun h => hiS (h ▸ Finset.mem_insert_self ..)
    have hmiss : i ∉ (Finset.Icc 1 i).image (fun k => k ^ 2) := by
      intro h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      apply hiS (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, ?_, rfl⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hin⟩, hin⟩
    simp [signedTheta, coeff_rescale, coeff_squareThetaSeries, hi₀, hmiss]]
  have h₀ : coeff 0 signedTheta = 1 := by
    simpa [signedTheta, coeff_rescale] using coeff_squareThetaSeries_small.1
  rw [Finset.sum_insert hzero, h₀, one_mul, Nat.sub_zero,
    Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  rw [coeff_signedTheta_square k hk₁, mul_assoc]

private noncomputable abbrev oddCountsSeries : ℤ⟦X⟧ :=
  mk fun n => (overpartitionOddPartsCount (2 * n + 1) : ℤ)

private noncomputable abbrev oddThetaSeries : ℤ⟦X⟧ :=
  mk fun n => coeff (2 * n + 1) squareThetaSeries

private lemma signedTheta_mul_oddCounts :
    signedTheta * oddCountsSeries = oddThetaSeries := by
  ext n
  rw [coeff_signedTheta_mul, coeff_mk, coeff_mk]
  have hsets : (Finset.Icc 1 (2 * n + 1)).filter (fun k => 2 * k ^ 2 ≤ 2 * n + 1) =
      (Finset.Icc 1 n).filter (fun k => k ^ 2 ≤ n) := by
    ext k
    have hk : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have h := overpartitionOdd_square_recurrence (2 * n + 1)
  rw [hsets, ← coeff_squareThetaSeries] at h
  refine (congrArg (fun z => (overpartitionOddPartsCount (2 * n + 1) : ℤ) + 2 * z)
    (Finset.sum_congr rfl fun k hk => ?_)).trans h
  have hkn := (Finset.mem_filter.mp hk).2
  rw [coeff_mk]
  have he : 2 * (n - k ^ 2) + 1 = 2 * n + 1 - 2 * k ^ 2 := by omega
  rw [he]

private lemma oddCounts_eq_genFun_mul_oddTheta :
    oddCountsSeries = Nat.Partition.genFun (fun _ _ => (2 : ℤ)) * oddThetaSeries := by
  have hinv : signedTheta * Nat.Partition.genFun (fun _ _ => (2 : ℤ)) = 1 := by
    have h := congrArg (rescale (-1 : ℤ))
      overpartitionOdd_square_recurrence.theta_mul_rescale_genFun
    simpa [map_mul, map_one, rescale_rescale] using h
  calc
    oddCountsSeries = (signedTheta * Nat.Partition.genFun (fun _ _ => (2 : ℤ))) *
        oddCountsSeries := by rw [hinv, one_mul]
    _ = Nat.Partition.genFun (fun _ _ => (2 : ℤ)) * oddThetaSeries := by
      rw [mul_comm signedTheta, mul_assoc, signedTheta_mul_oddCounts]

private lemma odd_square_iff (n : ℕ) :
    2 * n + 1 ∈ (Finset.Icc 1 (2 * n + 1)).image (fun m => m ^ 2) ↔
      ∃ k : ℕ, 2 * k * (k + 1) = n := by
  constructor
  · intro h
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp h
    have hodd : Odd m := by
      have hs : Odd (m ^ 2) := ⟨n, by omega⟩
      exact (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp hs
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    rw [hk] at hm
    nlinarith only [hm]
  · rintro ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨2 * k + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by ring⟩
    nlinarith

open scoped Classical in
private lemma coeff_oddTheta (n : ℕ) :
    coeff n oddThetaSeries = if ∃ k : ℕ, 2 * k * (k + 1) = n then 2 else 0 := by
  rw [coeff_mk, coeff_squareThetaSeries, ite_eq_right (by omega)]
  simp only [odd_square_iff]

private lemma double_triangular_injective :
    Function.Injective (fun k : ℕ => 2 * k * (k + 1)) := by
  intro a b hab
  nlinarith

@[expose] public section

/-- **Overpartitions of odd numbers into odd parts.** Let $\mathrm{po}(m)$ be the number of
overpartitions of $m$ into odd parts and $\overline{p}(m)$ the number of overpartitions of $m$.
For every natural number $n$,
$\mathrm{po}(2n+1) = 2 \sum_k \overline{p}(n - 2k(k+1))$, the sum running over the natural
numbers $k$ with $2k(k+1) \le n$.

With the partition function $p$ in place of $\overline{p}$ the identity fails at $n = 1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 9 (`integers-2026-A60-thm-9`). -/
public theorem overpartitionOdd_odd_eq_two_mul_sum_overpartition (n : ℕ) :
    overpartitionOddPartsCount (2 * n + 1) =
      2 * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 2 * k * (k + 1) ≤ n),
        Nat.card (Nat.Overpartition (n - 2 * k * (k + 1))) := by
  classical
  rw [← Nat.cast_inj (R := ℤ)]
  rw [← coeff_mk n (fun m => (overpartitionOddPartsCount (2 * m + 1) : ℤ))]
  change coeff n oddCountsSeries = _
  rw [oddCounts_eq_genFun_mul_oddTheta, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let S := (Finset.range (n + 1)).filter fun k => 2 * k * (k + 1) ≤ n
  let degrees := S.image (fun k => 2 * k * (k + 1))
  have hsub : degrees ⊆ Finset.range (n + 1) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  rw [← Finset.sum_subset hsub fun i hi hiS => by
    have hmiss : ¬ ∃ k : ℕ, 2 * k * (k + 1) = i := by
      rintro ⟨k, rfl⟩
      have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hk : k ≤ 2 * k * (k + 1) := by nlinarith
      apply hiS (Finset.mem_image.mpr ⟨k, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hin⟩
    rw [coeff_oddTheta, ite_eq_right hmiss, zero_mul]]
  rw [Finset.sum_image (fun _ _ _ _ h => double_triangular_injective h)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_oddTheta, ite_eq_left ⟨k, rfl⟩, ← overpartition_card_eq_coeff_genFun]

end

end MetaMathlibExt
