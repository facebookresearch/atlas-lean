/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
public import MathlibExt.Combinatorics.Enumerative.Partition.PartsNotTwoModFourTriangularSumEven
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Overpartitions into odd parts and triangular numbers

The odd-part overpartition series is the product of the triangular theta series and the
series counting partitions with no part congruent to two modulo four. Comparing coefficients
gives the finite triangular sum for every natural number, including zero.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 11.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

private noncomputable abbrev restrictedPartsSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (partsNotTwoModFourCount n : ℤ)

private theorem divisibleEuler_hasProd (d : ℕ) (hd : 0 < d) :
    HasProd (fun i : ℕ => if d ∣ i + 1 then (1 : ℤ⟦X⟧) - X ^ (i + 1) else 1)
      (qEulerProduct d) := by
  have hm : Multipliable (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (d * (i + 1))) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
      Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro i hi
    rw [order_neg, order_X_pow]
    norm_cast
    nlinarith
  have hinj : Function.Injective (fun k : ℕ => d * (k + 1) - 1) := by
    intro a b h
    change d * (a + 1) - 1 = d * (b + 1) - 1 at h
    have ha : 0 < d * (a + 1) := Nat.mul_pos hd (Nat.succ_pos a)
    have hb : 0 < d * (b + 1) := Nat.mul_pos hd (Nat.succ_pos b)
    have he : d * (a + 1) = d * (b + 1) := by omega
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd he)
  apply (hinj.hasProd_iff ?_).mp
  · refine hm.hasProd.congr_fun fun k => ?_
    have hpos : 0 < d * (k + 1) := Nat.mul_pos hd (Nat.succ_pos k)
    have he : d * (k + 1) - 1 + 1 = d * (k + 1) := by omega
    simp only [Function.comp_def, he, dvd_mul_right, ite_true]
  · intro i hi
    apply ite_eq_right
    intro hdiv
    obtain ⟨k, hk⟩ := hdiv
    apply hi
    have hkpos : 0 < k := by nlinarith
    refine ⟨k - 1, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hkpos]
    omega

private theorem restricted_mul_euler :
    restrictedPartsSeries *
      (qEulerProduct 1 * qEulerProduct 4) = qEulerProduct 2 := by
  have hP := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun i => i % 4 ≠ 2)
  have hE := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h4 := divisibleEuler_hasProd 4 (by decide)
  have h2 := divisibleEuler_hasProd 2 (by decide)
  rw [qEulerProduct_one, ← mul_assoc]
  apply ((hP.mul hE).mul h4).unique
  refine h2.congr_fun fun i => ?_
  have hg : (∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) = 1 := by
    simpa only [pow_mul] using
      WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (show constantCoeff ((X : ℤ⟦X⟧) ^ (i + 1)) = 0 by simp)
  by_cases hmod : (i + 1) % 4 = 2
  · have h4n : ¬ 4 ∣ i + 1 := by omega
    have h2y : 2 ∣ i + 1 := by omega
    simp [hmod, h4n, h2y]
  · rw [ite_eq_left hmod, hg, one_mul]
    by_cases h4y : 4 ∣ i + 1
    · have h2y : 2 ∣ i + 1 := dvd_trans (by decide : 2 ∣ 4) h4y
      simp [h4y, h2y]
    · have h2n : ¬ 2 ∣ i + 1 := by omega
      simp [h4y, h2n]

private theorem oddPartsSeries_eq_triangular_mul :
    overpartitionOddPartsSeries = triangularThetaSeries * restrictedPartsSeries := by
  obtain ⟨D, hD, _⟩ := Nat.Partition.exists_hasProd_oddDistincts
  have hP := restricted_mul_euler
  have hDprod := oddDistinctParts_mul_euler hD
  have hnonzero (k : ℕ) (hk : 1 ≤ k) : qEulerProduct k ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp [constantCoeff_qEulerProduct hk] at hc
  have hPD : restrictedPartsSeries * qEulerProduct 2 = D := by
    apply mul_right_cancel₀ (mul_ne_zero (hnonzero 1 le_rfl) (hnonzero 4 (by decide)))
    calc
      (restrictedPartsSeries * qEulerProduct 2) * (qEulerProduct 1 * qEulerProduct 4) =
          (restrictedPartsSeries * (qEulerProduct 1 * qEulerProduct 4)) * qEulerProduct 2 := by
        ring
      _ = qEulerProduct 2 ^ 2 := by rw [hP]; ring
      _ = D * (qEulerProduct 1 * qEulerProduct 4) := hDprod.symm
  apply mul_left_cancel₀ (hnonzero 1 le_rfl)
  rw [qEulerProduct_one, pentagonal_mul_overpartitionOddPartsSeries hD, ← hPD]
  have hT := triangularThetaSeries_mul_pentagonal
  rw [← qEulerProduct_eq_expand 2 two_ne_zero] at hT ⊢
  calc
    qEulerProduct 2 * (restrictedPartsSeries * qEulerProduct 2) =
        (triangularThetaSeries * pentagonalSeries ℤ) * restrictedPartsSeries := by
      rw [hT]
      ring
    _ = pentagonalSeries ℤ * (triangularThetaSeries * restrictedPartsSeries) := by ring

private theorem coeff_triangular_mul (F : ℤ⟦X⟧) (n : ℕ) :
    coeff n (triangularThetaSeries * F) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        coeff (n - k * (k + 1) / 2) F := by
  let t (k : ℕ) := k * (k + 1) / 2
  have hbound (k : ℕ) : k ≤ t k := by
    cases k with
    | zero => simp [t]
    | succ k =>
      change k + 1 ≤ (k + 1) * (k + 2) / 2
      have hmod := Nat.mod_lt ((k + 1) * (k + 2)) (by decide : 0 < 2)
      have hdiv := Nat.mod_add_div ((k + 1) * (k + 2)) 2
      nlinarith [Nat.zero_le (k * k)]
  have hc (i : ℕ) (hi : i ≤ n) :
      coeff i triangularThetaSeries =
        ∑ k ∈ Finset.range (n + 1), if t k = i then (1 : ℤ) else 0 := by
    rw [triangularThetaSeries, coeff_mk, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
    apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hi 1))
    intro k hk hki
    rw [ite_eq_right]
    intro he
    change t k = i at he
    have hsmall := hbound k
    simp only [Finset.mem_range] at hki
    omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ i ∈ Finset.range (n + 1), coeff i triangularThetaSeries * coeff (n - i) F) = _
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        if t k = i then coeff (n - i) F else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs <;> simp
    _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if t k = i then coeff (n - i) F else 0 := Finset.sum_comm
    _ = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => t k ≤ n),
        coeff (n - t k) F := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- **Overpartitions into odd parts from partitions with no part congruent to 2 modulo 4.**
Let $\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $P_2(m)$ the
number of partitions of $m$ with no part congruent to $2$ modulo $4$. For every natural
number $n$, $\mathrm{po}(n) = \sum_k P_2(n - k(k+1)/2)$, the sum running over the natural
numbers $k$ with $k(k+1)/2 \le n$.

The case $n = 0$ is included: there both sides equal $1$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 11 (`integers-2026-A60-thm-11`). -/
public theorem overpartitionOdd_eq_sum_partsNotTwoModFour_triangular (n : ℕ) :
    overpartitionOddPartsCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        partsNotTwoModFourCount (n - k * (k + 1) / 2) := by
  have h := congrArg (coeff n) oddPartsSeries_eq_triangular_mul
  rw [coeff_overpartitionOddPartsSeries, coeff_triangular_mul] at h
  simp only [restrictedPartsSeries, coeff_mk, ← Nat.cast_sum] at h
  exact_mod_cast h

end MetaMathlibExt
