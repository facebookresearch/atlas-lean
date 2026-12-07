/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# An alternating binomial sum truncated by `min k d`

For `1 ≤ d` and `d + 1 ≤ n`,
`∑_{k=0}^{n} (-1)^(n-k) C(n, k) min(k, d) = (-1)^(n-d) C(n - 2, d - 1)`.

## Main declarations

* `Nat.sum_range_neg_one_pow_mul_choose_mul_min`
-/

@[expose] public section

open Finset Nat

private lemma neg_one_pow_sub_aux {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℤ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
  have h := pow_add (-1 : ℤ) (n - k) k
  rw [Nat.sub_add_cancel hk] at h
  have hsq : ((-1 : ℤ) ^ k) * ((-1) ^ k) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨k, by omega⟩
  calc (-1 : ℤ) ^ (n - k)
      = (-1) ^ (n - k) * (((-1) ^ k) * ((-1) ^ k)) := by rw [hsq, mul_one]
    _ = ((-1) ^ (n - k) * (-1) ^ k) * (-1) ^ k := by ring
    _ = (-1) ^ n * (-1) ^ k := by rw [h]

namespace Nat

/-- For `1 ≤ d` and `d + 1 ≤ n`,
`∑ k ∈ range (n + 1), (-1)^(n - k) * C(n, k) * min k d = (-1)^(n - d) * C(n - 2, d - 1)`. -/
theorem sum_range_neg_one_pow_mul_choose_mul_min (d n : ℕ) (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * ↑(n.choose k) * ↑(min k d)) =
    (-1 : ℤ) ^ (n - d) * ↑((n - 2).choose (d - 1)) := by
  have hdn : d ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hfactor : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ↑(n.choose k) * ↑(min k d) =
      (-1 : ℤ) ^ n * ((-1) ^ k * ↑(n.choose k) * ↑(min k d)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [neg_one_pow_sub_aux (by omega : k ≤ n)]
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, neg_one_pow_sub_aux hdn]
  rw [show (-1 : ℤ) ^ n * (-1) ^ d * ↑((n - 2).choose (d - 1)) =
    (-1 : ℤ) ^ n * ((-1) ^ d * ↑((n - 2).choose (d - 1))) from by ring]
  congr 1
  have hsplit : n + 1 = (d + 1) + (n - d) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hmin1 : ∀ k ∈ Finset.range (d + 1),
      (-1 : ℤ) ^ k * ↑(n.choose k) * ↑(min k d) =
      (-1 : ℤ) ^ k * ↑(n.choose k) * ↑k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have : min k d = k := Nat.min_eq_left (by omega)
    rw [this]
  have hmin2 : ∀ k ∈ Finset.range (n - d),
      (-1 : ℤ) ^ (d + 1 + k) * ↑(n.choose (d + 1 + k)) * ↑(min (d + 1 + k) d) =
      ↑d * ((-1 : ℤ) ^ (d + 1 + k) * ↑(n.choose (d + 1 + k))) := by
    intro k _
    have : min (d + 1 + k) d = d := Nat.min_eq_right (by omega)
    rw [this]; ring
  rw [Finset.sum_congr rfl hmin1, Finset.sum_congr rfl hmin2, ← Finset.mul_sum]
  have hfull : ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * ↑(n.choose k)) = 0 :=
    Int.alternating_sum_range_choose_of_ne (by omega)
  have hreindex : ∑ k ∈ Finset.range (n - d), ((-1 : ℤ) ^ (d + 1 + k) * ↑(n.choose (d + 1 + k))) =
      -(∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k * ↑(n.choose k))) := by
    have hsplit2 : ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * ↑(n.choose k)) =
        ∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k * ↑(n.choose k)) +
        ∑ k ∈ Finset.range (n - d), ((-1 : ℤ) ^ (d + 1 + k) * ↑(n.choose (d + 1 + k))) := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_range_add]
    linarith
  have hpartial : ∑ k ∈ Finset.range (d + 1), ((-1 : ℤ) ^ k * ↑(n.choose k)) =
      (-1) ^ d * ↑((n - 1).choose d) := by
    have hn1 : n = n - 1 + 1 := by omega
    conv_lhs => arg 2; ext k; rw [hn1]
    exact Int.alternating_sum_range_choose_eq_choose
  rw [hreindex, hpartial]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero]
  have habsorb : ∀ k ∈ Finset.range d,
      ((-1 : ℤ) ^ (k + 1) * ↑(n.choose (k + 1)) * ↑(k + 1)) =
      -(↑n * ((-1 : ℤ) ^ k * ↑((n - 1).choose k))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := Nat.add_one_mul_choose_eq (n - 1) k
    have hn' : n - 1 + 1 = n := by omega
    rw [hn'] at h
    have hnat' : (↑(n.choose (k + 1)) : ℤ) * ↑(k + 1) = ↑n * ↑((n - 1).choose k) := by
      exact_mod_cast h.symm
    linear_combination -((-1 : ℤ) ^ k * hnat')
  rw [Finset.sum_congr rfl habsorb, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hpartial2 : ∑ k ∈ Finset.range d, ((-1 : ℤ) ^ k * ↑((n - 1).choose k)) =
      (-1) ^ (d - 1) * ↑((n - 2).choose (d - 1)) := by
    have hd1 : d = d - 1 + 1 := by omega
    have hn2' : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [hd1]; arg 2; ext k; rw [hn2']
    exact Int.alternating_sum_range_choose_eq_choose
  rw [hpartial2]
  have habsorb2 : (↑d : ℤ) * ↑((n - 1).choose d) = ↑(n - 1) * ↑((n - 2).choose (d - 1)) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (d - 1)
    have hn3 : n - 2 + 1 = n - 1 := by omega
    have hd2 : d - 1 + 1 = d := by omega
    rw [hn3, hd2] at h
    have hnat : (n - 1).choose d * d = (n - 1) * (n - 2).choose (d - 1) := h.symm
    exact_mod_cast (show d * (n - 1).choose d = (n - 1) * (n - 2).choose (d - 1) from by linarith)
  have hpow : (-1 : ℤ) ^ (d - 1) = -((-1) ^ d) := by
    have hd1 : d = d - 1 + 1 := by omega
    conv_rhs => rw [hd1, pow_succ]
    ring
  rw [hpow]
  have hn1_cast : (↑(n - 1) : ℤ) = ↑n - 1 := by omega
  linear_combination -((-1 : ℤ) ^ d * (↑((n - 2).choose (d - 1)) : ℤ)) * hn1_cast -
    (-1 : ℤ) ^ d * habsorb2

end Nat
