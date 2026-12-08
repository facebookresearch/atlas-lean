/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Star.Int

/-!
# A square-weighted sum of binomial coefficients

For every `n`, `∑ k ≤ n, (k + 1) ^ 2 * C(2n + 2, n - k) = (n + 1) * 4 ^ n`: the second moment of the
row `2n + 2` of Pascal's triangle about its centre.

## Main results

* `Nat.sum_range_succ_sq_mul_choose`
-/

@[expose] public section

open Finset Nat

private lemma double_absorption (N j : ℕ) (hj : 2 ≤ j) (hjN : j ≤ N) :
    j * (j - 1) * N.choose j = N * (N - 1) * (N - 2).choose (j - 2) := by
  have h1 := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N from by omega, show j - 1 + 1 = j from by omega] at h1
  have h2 := Nat.add_one_mul_choose_eq (N - 2) (j - 2)
  rw [show N - 2 + 1 = N - 1 from by omega, show j - 2 + 1 = j - 1 from by omega] at h2
  nlinarith

private lemma sum_descFactorial_mul_choose (N : ℕ) (hN : 2 ≤ N) :
    (∑ j ∈ Finset.range (N + 1), j * (j - 1) * N.choose j) = N * (N - 1) * 2 ^ (N - 2) := by
  have h01 : (∑ j ∈ Finset.range 2, j * (j - 1) * N.choose j) = 0 := by
    simp [Finset.sum_range_succ]
  rw [show N + 1 = 2 + (N - 1) from by omega, Finset.sum_range_add, h01, zero_add]
  have hterm : ∀ j ∈ Finset.range (N - 1),
    (2 + j) * (2 + j - 1) * N.choose (2 + j) = N * (N - 1) * (N - 2).choose j := by
    intro j hj
    have hjN : 2 + j ≤ N := by have := Finset.mem_range.mp hj; omega
    have h := double_absorption N (2 + j) (by omega) hjN
    simp only [show 2 + j - 2 = j from by omega] at h; linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1; rw [show N - 1 = N - 2 + 1 from by omega]; exact Nat.sum_range_choose (N - 2)

private lemma sum_sq_mul_choose (N : ℕ) (hN : 2 ≤ N) :
    4 * (∑ j ∈ Finset.range (N + 1), j ^ 2 * N.choose j) = N * (N + 1) * 2 ^ N := by
  have hdecomp : ∀ j ∈ Finset.range (N + 1),
      j ^ 2 * N.choose j = j * (j - 1) * N.choose j + j * N.choose j := by
    intro j _; cases j with
    | zero => simp
    | succ j => simp only [succ_sub_succ_eq_sub, Nat.sub_zero]; ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
  rw [sum_descFactorial_mul_choose N hN, Nat.sum_range_mul_choose N]
  have h1 : 2 * 2 ^ (N - 2) = 2 ^ (N - 1) := by
    have : 2 ^ (N - 1) = 2 ^ ((N - 2) + 1) := by congr 1; omega
    rw [this, pow_succ]; ring
  have h2 : 4 * 2 ^ (N - 2) = 2 ^ N := by
    have : 2 ^ N = 2 ^ ((N - 2) + 2) := by congr 1; omega
    rw [this, pow_add]; norm_num; ring
  rw [h1.symm, h2.symm]; ring_nf; zify [show 1 ≤ N from by omega]; ring

private lemma key_equation (n : ℕ) :
    (n + 1) ^ 2 * (∑ j ∈ Finset.range (2*n+2+1), (2*n+2).choose j) +
    (∑ j ∈ Finset.range (2*n+2+1), j ^ 2 * (2*n+2).choose j) =
    2 * (n+1) * (∑ j ∈ Finset.range (2*n+2+1), j * (2*n+2).choose j) +
    2 * (∑ k ∈ Finset.range (n+1), (k+1) ^ 2 * (2*n+2).choose (n-k)) := by
  set N := 2 * n + 2
  let dist_sq : ℕ → ℕ := fun j => if j ≤ n + 1 then (n + 1 - j) ^ 2 else (j - (n + 1)) ^ 2
  have hterm : ∀ j, (n + 1) ^ 2 + j ^ 2 = 2 * (n + 1) * j + dist_sq j := by
    intro j; simp only [dist_sq]
    split_ifs with h
    · zify [h]; ring
    · zify [show n + 1 ≤ j from by omega]; ring
  have expand1 : (n+1)^2 * (∑ j ∈ range (N+1), N.choose j) +
    (∑ j ∈ range (N+1), j^2 * N.choose j) =
    (∑ j ∈ range (N+1), ((n+1)^2 + j^2) * N.choose j) := by
    simp only [Nat.add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have sum_eq : (∑ j ∈ range (N+1), ((n+1)^2 + j^2) * N.choose j) =
    (∑ j ∈ range (N+1), (2*(n+1)*j + dist_sq j) * N.choose j) :=
    Finset.sum_congr rfl (fun j _ => by rw [hterm j])
  have expand2 : (∑ j ∈ range (N+1), (2*(n+1)*j + dist_sq j) * N.choose j) =
    2*(n+1) * (∑ j ∈ range (N+1), j * N.choose j) +
    (∑ j ∈ range (N+1), dist_sq j * N.choose j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_); ring
  suffices hdist : (∑ j ∈ range (N+1), dist_sq j * N.choose j) =
    2 * (∑ k ∈ range (n+1), (k+1)^2 * N.choose (n-k)) by linarith [expand1, sum_eq, expand2]
  rw [show N + 1 = (n+1) + 1 + (n+1) from by omega]
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hmid : dist_sq (n + 1) * N.choose (n + 1) = 0 := by simp [dist_sq]
  simp only [hmid, add_zero]
  have hlower : (∑ j ∈ range (n+1), dist_sq j * N.choose j) =
    (∑ j ∈ range (n+1), (n+1-j)^2 * N.choose j) :=
    Finset.sum_congr rfl (fun j hj => by
      simp [dist_sq, show j ≤ n + 1 from by have := mem_range.mp hj; omega])
  have hupper : (∑ i ∈ range (n+1), dist_sq (n+1+1+i) * N.choose (n+1+1+i)) =
    (∑ i ∈ range (n+1), (i+1)^2 * N.choose (n-i)) :=
    Finset.sum_congr rfl (fun i hi => by
      have hin : i ≤ n := by have := mem_range.mp hi; omega
      simp only [dist_sq, show ¬(n+1+1+i ≤ n+1) from by omega, ite_false]
      have h1 : n + 1 + 1 + i - (n + 1) = i + 1 := by omega
      rw [h1]; congr 1
      have h2 : n + 1 + 1 + i = n + 2 + i := by omega
      rw [h2, ← Nat.choose_symm (show n + 2 + i ≤ N from by simp only [N]; omega)]
      congr 1; simp only [N]; omega)
  rw [hlower, hupper]
  have hlower_eq : (∑ j ∈ range (n+1), (n+1-j)^2 * N.choose j) =
    (∑ k ∈ range (n+1), (k+1)^2 * N.choose (n-k)) := by
    rw [← Finset.sum_flip]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := by have := mem_range.mp hj; omega
    have h1 : n + 1 - (n - j) = j + 1 := by omega
    rw [h1]
  rw [hlower_eq]; ring

namespace Nat

/-- `∑ k ∈ range (n + 1), (k + 1) ^ 2 * (2 * n + 2).choose (n - k) = (n + 1) * 4 ^ n`. -/
theorem sum_range_succ_sq_mul_choose (n : ℕ) :
    (Finset.range (n + 1)).sum (fun k =>
      (k + 1) ^ 2 * Nat.choose (2 * n + 2) (n - k))
        = (n + 1) * 4 ^ n := by
  set S := (Finset.range (n + 1)).sum (fun k =>
      (k + 1) ^ 2 * Nat.choose (2 * n + 2) (n - k)) with hS_def
  have hkey := key_equation n
  rw [Nat.sum_range_choose, Nat.sum_range_mul_choose] at hkey
  have hsq := sum_sq_mul_choose (2*n+2) (by omega : 2 ≤ 2*n+2)
  have hkey4 : 4 * ((n + 1) ^ 2 * 2 ^ (2 * n + 2) +
    ∑ j ∈ Finset.range (2*n+2+1), j ^ 2 * (2*n+2).choose j) =
    4 * (2 * (n+1) * ((2*n+2) * 2 ^ (2*n+2-1)) + 2 * S) := by omega
  rw [Nat.mul_add, hsq] at hkey4
  have hpow1 : 2 ^ (2 * n + 2 - 1) = 2 * 4 ^ n := by
    rw [show 2 * n + 2 - 1 = 2 * n + 1 from by omega, pow_succ, pow_mul]; ring
  have hpow2 : 2 ^ (2 * n + 2) = 4 * 4 ^ n := by
    rw [show 2 * n + 2 = 2 * (n + 1) from by ring, pow_mul]; norm_num; ring
  rw [hpow1, hpow2] at hkey4
  nlinarith

end Nat
