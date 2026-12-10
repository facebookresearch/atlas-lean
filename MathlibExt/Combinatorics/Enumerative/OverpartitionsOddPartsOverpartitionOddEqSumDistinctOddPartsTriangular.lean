/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DistinctOddPartsTriangularParity
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionOddSquareRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.OddDistinctsPentagonalRecurrence
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

/-!
# Overpartitions into odd parts as a triangular convolution

The integer generating function for partitions whose odd parts are distinct, multiplied
by the triangular theta series, counts overpartitions into odd parts. The proof combines
Gauss's triangular identity with Euler cancellation and then compares coefficients.

## References

* Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd Parts*,
  INTEGERS 26 (2026), Article A60, Theorem 6.
-/

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

private def distinctOddWeight (i c : ℕ) : ℤ := if Odd i → c = 1 then 1 else 0

private noncomputable abbrev distinctOddSeries := Nat.Partition.genFun distinctOddWeight

private lemma coeff_distinctOddSeries (n : ℕ) :
    coeff n distinctOddSeries = (distinctOddPartsCount n : ℤ) := by
  classical
  simp only [Nat.Partition.coeff_genFun, Finsupp.prod, distinctOddWeight]
  simp_rw [prod_boole]
  rw [sum_boole, distinctOddPartsCount]
  congr 2
  ext p
  simp only [mem_filter, mem_univ, true_and, Multiset.toFinsupp_support,
    Multiset.toFinsupp_apply, Multiset.mem_toFinset]

private noncomputable def distinctOddFactor (i : ℕ) : ℤ⟦X⟧ :=
  1 + ∑' j : ℕ, distinctOddWeight i (j + 1) • X ^ (i * (j + 1))

private lemma distinctOddFactor_mul (i : ℕ) (hi : i ≠ 0) :
    distinctOddFactor i * (if Even i then 1 - X ^ i else 1) =
      if Odd i then 1 + X ^ i else 1 := by
  by_cases ho : Odd i
  · have he : ¬ Even i := Nat.not_even_iff_odd.mpr ho
    rw [ite_eq_right he, mul_one, ite_eq_left ho, distinctOddFactor, tsum_eq_single 0]
    · simp [distinctOddWeight]
    · intro j hj
      simp [distinctOddWeight, ho, hj]
  · have he := Nat.not_odd_iff_even.mp ho
    have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero
      (show constantCoeff ((X : ℤ⟦X⟧) ^ i) = 0 by simp [hi])
    have hf : distinctOddFactor i = ∑' j : ℕ, (X ^ i) ^ j := by
      simpa [distinctOddFactor, distinctOddWeight, ho, pow_mul] using
        hs.sum_add_tsum_nat_add 1
    rw [ite_eq_left he, ite_eq_right ho, hf]
    exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hi])

private lemma distinctOddSeries_mul_eulerTwo {D : ℤ⟦X⟧}
    (hD : HasProd (fun j : ℕ => (1 : ℤ⟦X⟧) + X ^ (2 * j + 1)) D) :
    distinctOddSeries * expand 2 two_ne_zero (pentagonalSeries ℤ) = D := by
  let e (i : ℕ) : ℤ⟦X⟧ := if Even i then 1 - X ^ i else 1
  let d (i : ℕ) : ℤ⟦X⟧ := if Odd i then 1 + X ^ i else 1
  have h2 : Multipliable (fun j : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (j + 1))) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
      Filter.eventually_atTop.mpr ⟨n, fun j hj => ?_⟩
    rw [order_neg, order_X_pow]
    norm_cast
    omega
  have hEven : HasProd (fun j : ℕ => e (j + 1))
      (expand 2 two_ne_zero (pentagonalSeries ℤ)) := by
    have hprod : HasProd (fun j : ℕ => (1 : ℤ⟦X⟧) - X ^ (2 * (j + 1)))
        (qEulerProduct 2) := h2.hasProd
    rw [qEulerProduct_eq_expand 2 two_ne_zero] at hprod
    simpa only [one_mul] using HasProd.even_mul_odd
      (f := fun j : ℕ => e (j + 1))
      (hasProd_one.congr_fun (fun j => by simp [e, parity_simps]))
      (hprod.congr_fun (fun j => by simp [e, parity_simps, Nat.mul_add, Nat.add_assoc]))
  have hFactors : HasProd (fun j : ℕ => distinctOddFactor (j + 1)) distinctOddSeries :=
    Nat.Partition.hasProd_genFun distinctOddWeight
  have hResult := (hFactors.mul hEven).congr_fun
    (fun j => (distinctOddFactor_mul (j + 1) (Nat.succ_ne_zero j)).symm)
  have hOdd : HasProd (fun j : ℕ => d (j + 1)) D := by
    simpa only [mul_one] using HasProd.even_mul_odd
      (f := fun j : ℕ => d (j + 1))
      (hD.congr_fun (fun j => by simp [d, parity_simps]))
      (hasProd_one.congr_fun (fun j => by simp [d, parity_simps]))
  exact hResult.unique hOdd

private lemma triangular_mul_distinctOddSeries :
    triangularThetaSeries * distinctOddSeries = overpartitionOddPartsSeries := by
  obtain ⟨D, hD, _⟩ := Nat.Partition.exists_hasProd_oddDistincts
  have hEuler : pentagonalSeries ℤ ≠ 0 := by
    intro h
    have hc := congrArg (coeff 0) h
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 1), map_zero] at hc
    exact one_ne_zero hc
  apply mul_left_cancel₀ hEuler
  calc
    pentagonalSeries ℤ * (triangularThetaSeries * distinctOddSeries) =
        (triangularThetaSeries * pentagonalSeries ℤ) * distinctOddSeries := by ring
    _ = expand 2 two_ne_zero (pentagonalSeries ℤ) * D := by
      rw [triangularThetaSeries_mul_pentagonal, pow_two]
      calc
        _ = expand 2 two_ne_zero (pentagonalSeries ℤ) *
            (distinctOddSeries * expand 2 two_ne_zero (pentagonalSeries ℤ)) := by ring
        _ = _ := by rw [distinctOddSeries_mul_eulerTwo hD]
    _ = pentagonalSeries ℤ * overpartitionOddPartsSeries :=
      (pentagonal_mul_overpartitionOddPartsSeries hD).symm

/-- **Overpartitions into odd parts from partitions with distinct odd parts.** Let
$\mathrm{po}(m)$ be the number of overpartitions of $m$ into odd parts and $\mathrm{pod}(m)$
the number of partitions of $m$ whose odd parts are distinct. For every natural number $n$,
$\mathrm{po}(n) = \sum_k \mathrm{pod}(n - k(k+1)/2)$, the sum running over the natural
numbers $k$ with $k(k+1)/2 \le n$.

Source: Deepthi G. and S. Chandankumar, *Linear Relations for Overpartitions into Odd
Parts*, INTEGERS 26 (2026), Article A60, Theorem 6 (`integers-2026-A60-thm-6`). -/
public theorem overpartitionOdd_eq_sum_distinctOddParts_triangular (n : ℕ) :
    overpartitionOddPartsCount n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k * (k + 1) / 2 ≤ n),
        distinctOddPartsCount (n - k * (k + 1) / 2)
    := by
  classical
  have h := congrArg (coeff n) triangular_mul_distinctOddSeries
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_overpartitionOddPartsSeries] at h
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum]
  refine (Eq.trans ?_ h).symm
  rw [sum_filter]
  calc
    ∑ k ∈ range (n + 1), (if k * (k + 1) / 2 ≤ n then
        (distinctOddPartsCount (n - k * (k + 1) / 2) : ℤ) else 0) =
        ∑ i ∈ range (n + 1), ∑ k ∈ range (n + 1),
          (if k * (k + 1) / 2 = i then (distinctOddPartsCount (n - i) : ℤ) else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k * (k + 1) / 2 ≤ n
      · rw [ite_eq_left hk, sum_eq_single_of_mem (k * (k + 1) / 2)
          (mem_range.mpr (Nat.lt_succ_of_le hk))]
        · simp
        · intro i _ hi
          exact ite_eq_right (Ne.symm hi)
      · rw [ite_eq_right hk]
        symm
        refine sum_eq_zero fun i hi => ite_eq_right fun he => hk ?_
        exact he ▸ Nat.le_of_lt_succ (mem_range.mp hi)
    _ = ∑ i ∈ range (n + 1), coeff i triangularThetaSeries *
        coeff (n - i) distinctOddSeries := by
      refine sum_congr rfl fun i hi => ?_
      rw [coeff_distinctOddSeries, triangularThetaSeries, coeff_mk, ← sum_boole,
        sum_mul]
      simp_rw [ite_mul, one_mul, zero_mul]
      symm
      refine sum_subset (range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hi)))) ?_
      intro k hk hki
      apply ite_eq_right
      intro he
      apply hki
      apply mem_range.mpr
      have hle : k ≤ k * (k + 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
        cases k <;> nlinarith
      exact Nat.lt_succ_of_le (hle.trans_eq he)

end MetaMathlibExt
