/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesF1SqTwoDissection

/-!
# Coefficient tests for the square Euler-product dissection

Finite Euler products give coefficient tables through degree seventeen. These tests compute
both sides independently at degrees four, eight, nine, sixteen, and seventeen, and apply the
dissection by rewriting at degrees eight and seventeen. The even and odd checks include the
contributions of `f₄`, `f₈`, and `f₁₆`, including the negatively signed shifted term.

## References

* S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
  Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 1, eq. (39).
-/

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OvercubicPartitionTriplesF1SqTwoDissection

local notation "𝔣" => qEulerProduct

private lemma euler_coeff_finite (k n : ℕ) (hk : 0 < k) :
    coeff n (𝔣 k) = coeff n (∏ i ∈ Finset.range (n + 1),
      ((1 : ℤ⟦X⟧) - X ^ (k * (i + 1)))) := by
  have hm : Multipliable (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1))) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d =>
      Filter.eventually_atTop.mpr ⟨d, ?_⟩
    intro i hi
    rw [order_neg, order_X_pow]
    exact_mod_cast (show d < k * (i + 1) by nlinarith)
  have hlim := (WithPiTopology.continuous_coeff ℤ n).tendsto _ |>.comp
    hm.hasProd.tendsto_prod_nat
  change Filter.Tendsto _ _ (nhds (coeff n (𝔣 k))) at hlim
  apply tendsto_nhds_unique hlim
  apply tendsto_nhds_of_eventually_eq
  refine Filter.eventually_atTop.mpr ⟨n + 1, ?_⟩
  intro m hm
  have hsplit : m = (n + 1) + (m - (n + 1)) := by omega
  change coeff n (∏ i ∈ Finset.range m, ((1 : ℤ⟦X⟧) - X ^ (k * (i + 1)))) = _
  rw [hsplit, Finset.prod_range_add]
  apply coeff_mul_prod_one_sub_of_lt_order
  intro i hi
  rw [order_X_pow]
  exact_mod_cast (show n < k * (n + 1 + i + 1) by nlinarith)

private lemma euler_one_coeff_small (n : ℕ) (hn : n ≤ 17) :
    coeff n (𝔣 1) = if n = 0 then 1 else
      if n = 1 ∨ n = 2 ∨ n = 12 ∨ n = 15 then -1 else
      if n = 5 ∨ n = 7 then 1 else 0 := by
  rw [euler_coeff_finite 1 n (by decide)]
  interval_cases n <;>
    norm_num [Finset.prod_range_succ, mul_sub, coeff_mul_X_pow', map_sub, coeff_one, coeff_X]

private lemma euler_coeff_small (k n : ℕ) (hk : 0 < k) (hn : n ≤ 17) :
    coeff n (𝔣 k) = if k ∣ n then
      (if n / k = 0 then 1 else
        if n / k = 1 ∨ n / k = 2 ∨ n / k = 12 ∨ n / k = 15 then -1 else
        if n / k = 5 ∨ n / k = 7 then 1 else 0) else 0 := by
  rw [qEulerProduct_eq_expand k (by omega), coeff_expand]
  by_cases hd : k ∣ n
  · simp only [ite_eq_left hd]
    rw [← qEulerProduct_one, euler_one_coeff_small _ ((Nat.div_le_self n k).trans hn)]
  · simp only [ite_eq_right hd]

private lemma euler_one_sq_coeff_small (n : ℕ) (hn : n ≤ 17) :
    coeff n (𝔣 1 ^ 2) =
      ([1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0] : List ℤ).getD n 0 := by
  interval_cases n <;>
    simp (disch := decide) [pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_coeff_small]

private lemma euler_sq_coeff_small (k n : ℕ) (hk : 0 < k) (hn : n ≤ 17) :
    coeff n (𝔣 k ^ 2) = if k ∣ n then
      ([1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0] : List ℤ).getD (n / k) 0
      else 0 := by
  rw [qEulerProduct_eq_expand k (by omega), ← map_pow, coeff_expand]
  by_cases hd : k ∣ n
  · simp only [ite_eq_left hd]
    rw [← qEulerProduct_one, euler_one_sq_coeff_small _ ((Nat.div_le_self n k).trans hn)]
  · simp only [ite_eq_right hd]

private lemma euler_eight_pow_six_coeff_small (n : ℕ) (hn : n ≤ 17) :
    coeff n (𝔣 8 ^ 6) = if n = 0 then 1 else if n = 8 then -6 else
      if n = 16 then 9 else 0 := by
  rw [qEulerProduct_eq_expand 8 (by decide), ← map_pow, coeff_expand]
  interval_cases n <;>
    simp (disch := decide) [← qEulerProduct_one, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_coeff_small]

private lemma euler_sixteen_pow_four_coeff_small (n : ℕ) (hn : n ≤ 17) :
    coeff n (𝔣 16 ^ 4) = if n = 0 then 1 else if n = 16 then -4 else 0 := by
  rw [qEulerProduct_eq_expand 16 (by decide), ← map_pow, coeff_expand]
  interval_cases n <;>
    simp (disch := decide) [← qEulerProduct_one, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_coeff_small]

example :
    coeff 4 (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) = -1 ∧
    coeff 4 (𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) = -1 := by
  constructor <;>
    simp (disch := decide) [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_sq_coeff_small, euler_coeff_small, euler_eight_pow_six_coeff_small,
      euler_sixteen_pow_four_coeff_small, coeff_X, map_sub]

example :
    coeff 8 (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) = -6 ∧
    coeff 8 (𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) = -6 := by
  constructor <;>
    simp (disch := decide) [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_sq_coeff_small, euler_coeff_small, euler_eight_pow_six_coeff_small,
      euler_sixteen_pow_four_coeff_small, coeff_X, map_sub]

example :
    coeff 9 (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) = -2 ∧
    coeff 9 (𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) = -2 := by
  constructor <;>
    simp (disch := decide) [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_sq_coeff_small, euler_coeff_small, euler_eight_pow_six_coeff_small,
      euler_sixteen_pow_four_coeff_small, coeff_X, map_sub]

example :
    coeff 16 (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) = 9 ∧
    coeff 16 (𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) = 9 := by
  constructor <;>
    simp (disch := decide) [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_sq_coeff_small, euler_coeff_small, euler_eight_pow_six_coeff_small,
      euler_sixteen_pow_four_coeff_small, coeff_X, map_sub]

example :
    coeff 17 (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) = 10 ∧
    coeff 17 (𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) = 10 := by
  constructor <;>
    simp (disch := decide) [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      euler_sq_coeff_small, euler_coeff_small, euler_eight_pow_six_coeff_small,
      euler_sixteen_pow_four_coeff_small, coeff_X, map_sub]

example : coeff 8 (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) = -6 := by
  rw [f1_sq_two_dissection]
  simp (disch := decide) [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    euler_sq_coeff_small, euler_coeff_small, euler_eight_pow_six_coeff_small,
    euler_sixteen_pow_four_coeff_small, coeff_X, map_sub]

example : coeff 17 (𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) = 10 := by
  rw [f1_sq_two_dissection]
  simp (disch := decide) [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    euler_sq_coeff_small, euler_coeff_small, euler_eight_pow_six_coeff_small,
    euler_sixteen_pow_four_coeff_small, coeff_X, map_sub]

end OvercubicPartitionTriplesF1SqTwoDissection
end MathlibExtTest.Combinatorics.Enumerative.Partition
