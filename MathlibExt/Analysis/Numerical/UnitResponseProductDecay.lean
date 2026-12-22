/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric decay from a bounded unit response

For a scalar recurrence with nonnegative gains, a bounded response to unit input
provides a time-dependent scale. Dividing the step by the next scale bounds the
weighted gain by `1 - 1/C` when the unit response is bounded above by `C`.
The resulting product estimate is uniform at positive restart times. The gain
at index zero need not obey this estimate, but it only contributes a fixed
factor to the product starting at zero.
-/

public section

open Filter Topology BigOperators

private theorem one_le_unitResponse_succ (q r : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hzero : r 0 = 0) (step : ∀ k, r (k + 1) = q k * r k + 1) (n : ℕ) :
    1 ≤ r (n + 1) := by
  induction n with
  | zero => simp [step 0, hzero]
  | succ n ih =>
    rw [step (n + 1)]
    exact le_add_of_nonneg_left (mul_nonneg (hq (n + 1)) (zero_le_one.trans ih))

/-- If the zero-initial response to unit input is bounded above by `C`, products of
nonnegative gains decay geometrically with a uniform bound at every positive restart. -/
theorem gain_product_le_geometric_of_bounded_unit_response (q r : ℕ → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hzero : r 0 = 0) (step : ∀ k, r (k + 1) = q k * r k + 1)
    {C : ℝ} (bounded : ∀ k, r k ≤ C) (N n : ℕ) (hN : 0 < N) :
    (∏ k ∈ Finset.range n, q (N + k)) ≤ C * (1 - 1 / C) ^ n := by
  have hC : 1 ≤ C := (one_le_unitResponse_succ q r hq hzero step 0).trans (bounded 1)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let rate : ℝ := 1 - 1 / C
  have rate0 : 0 ≤ rate := sub_nonneg.mpr (by
    simpa only [div_one] using one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hC)
  have weighted (k : ℕ) : q k * r k ≤ rate * r (k + 1) := by
    have divBound : r (k + 1) / C ≤ 1 := (div_le_iff₀ hCpos).mpr (by
      simpa only [one_mul] using bounded (k + 1))
    change q k * r k ≤ (1 - 1 / C) * r (k + 1)
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith [step k]
  let P (j : ℕ) := ∏ k ∈ Finset.range j, q (N + k)
  have scaled (j : ℕ) : P j * r N ≤ rate ^ j * r (N + j) := by
    induction j with
    | zero => simp [P]
    | succ j ih =>
      have next : P (j + 1) = P j * q (N + j) := Finset.prod_range_succ _ _
      rw [next, Nat.add_succ, pow_succ]
      calc
        (P j * q (N + j)) * r N = q (N + j) * (P j * r N) := by ring
        _ ≤ q (N + j) * (rate ^ j * r (N + j)) := mul_le_mul_of_nonneg_left ih (hq _)
        _ = rate ^ j * (q (N + j) * r (N + j)) := by ring
        _ ≤ rate ^ j * (rate * r (N + j + 1)) :=
          mul_le_mul_of_nonneg_left (weighted (N + j)) (pow_nonneg rate0 j)
        _ = rate ^ j * rate * r (N + j + 1) := by ring
  have rN : 1 ≤ r N := by
    cases N with
    | zero => exact (Nat.lt_irrefl 0 hN).elim
    | succ k => exact one_le_unitResponse_succ q r hq hzero step k
  have p0 : 0 ≤ P n := Finset.prod_nonneg (fun k _ ↦ hq (N + k))
  calc
    P n = P n * 1 := (mul_one _).symm
    _ ≤ P n * r N := mul_le_mul_of_nonneg_left rN p0
    _ ≤ rate ^ n * r (N + n) := scaled n
    _ ≤ rate ^ n * C := mul_le_mul_of_nonneg_left (bounded _) (pow_nonneg rate0 n)
    _ = C * (1 - 1 / C) ^ n := mul_comm _ _

/-- A bounded zero-initial response to unit input forces homogeneous products to
vanish from every fixed restart, including index zero. -/
theorem tendsto_gain_product_zero_of_bounded_unit_response (q r : ℕ → ℝ)
    (hq : ∀ k, 0 ≤ q k) (hzero : r 0 = 0) (step : ∀ k, r (k + 1) = q k * r k + 1)
    {C : ℝ} (bounded : ∀ k, r k ≤ C) (N : ℕ) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, q (N + k)) atTop (𝓝 0) := by
  have hC : 1 ≤ C := (one_le_unitResponse_succ q r hq hzero step 0).trans (bounded 1)
  have rate0 : 0 ≤ (1 : ℝ) - 1 / C := sub_nonneg.mpr (by
    simpa only [div_one] using one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hC)
  have rateLt : (1 : ℝ) - 1 / C < 1 :=
    sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans_le hC))
  have positiveRestart (K : ℕ) (hK : 0 < K) :
      Tendsto (fun n ↦ ∏ k ∈ Finset.range n, q (K + k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ Finset.prod_nonneg (fun k _ ↦ hq (K + k)))
      (fun n ↦ gain_product_le_geometric_of_bounded_unit_response q r hq hzero step bounded K n hK)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one rate0 rateLt).const_mul C
  cases N with
  | zero =>
    apply (tendsto_add_atTop_iff_nat 1).mp
    have shift (n : ℕ) : (∏ k ∈ Finset.range n, q (1 + k)) * q 0 =
        ∏ k ∈ Finset.range (n + 1), q (0 + k) := by
      simpa only [Nat.zero_add, Nat.add_comm 1] using (Finset.prod_range_succ' q n).symm
    simpa only [zero_mul, shift] using (positiveRestart 1 (Nat.succ_pos 0)).mul_const (q 0)
  | succ N => exact positiveRestart (N + 1) (Nat.succ_pos N)
