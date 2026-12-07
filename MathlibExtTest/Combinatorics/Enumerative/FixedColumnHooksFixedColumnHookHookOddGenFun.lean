/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookOddGenFun
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete counts for fixed column hooks in odd partitions

The odd and even column tests both count twelve partitions of twenty. Each generating function
contains several summands and a Gaussian factor with both indices strictly positive.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 12 (`integers-2025-A28-thm-12`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookOddGenFun

open PowerSeries MathlibExt MetaMathlibExt

private noncomputable def sampleSeries : ℚ⟦X⟧ :=
  (X ^ 14 + X ^ 16 + X ^ 18 + X ^ 18 + X ^ 20) * ((1 - X ^ 2) * (1 - X))⁻¹

private theorem sampleSeries_coeff : coeff 20 sampleSeries = 12 := by
  let D := (1 - (X : ℚ⟦X⟧) ^ 2) * (1 - X)
  have hD : D = 1 - X - X ^ 2 + X ^ 3 := by dsimp [D]; ring
  have h (i : ℕ) := congrArg (coeff i) (PowerSeries.mul_inv_cancel D (by simp [D]))
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  rw [PowerSeries.coeff_mul] at h1 h2 h3 h4 h5 h6
  norm_num [hD, Finset.antidiagonal, PowerSeries.coeff_X] at h1 h2 h3 h4 h5 h6
  have c0 : coeff 0 D⁻¹ = 1 := by simp [D]
  have c2 : coeff 2 D⁻¹ = 2 := by rw [hD]; linarith
  have c4 : coeff 4 D⁻¹ = 3 := by rw [hD]; linarith
  have c6 : coeff 6 D⁻¹ = 4 := by rw [hD]; linarith
  change coeff 20 ((X ^ 14 + X ^ 16 + X ^ 18 + X ^ 18 + X ^ 20) * D⁻¹) = 12
  simp only [add_mul, map_add]
  rw [coeff_X_pow_mul D⁻¹ 14 6, coeff_X_pow_mul D⁻¹ 16 4,
    coeff_X_pow_mul D⁻¹ 18 2, coeff_X_pow_mul D⁻¹ 20 0, c0, c2, c4, c6]
  norm_num

/-- Odd partitions of twenty with a `3`-fixed hook of length five in column three. -/
public theorem odd_column_count :
    (((Nat.Partition.odds 20).filter (fun p =>
      ((Finset.Icc 1 20).filter (fun s =>
        IsFixedColumnHook p 3 s 3 ∧ partitionHookLength p s 3 = 5)).Nonempty)).card : ℚ) = 12 := by
  have h := fixedColumnHook_hook_odd_genFun 20 3 5 3 (by decide) (by decide) (by norm_num)
  dsimp only at h
  have hI : (Finset.Icc 1 5).filter Odd = {1, 3, 5} := by decide
  conv at h =>
    rhs
    rw [ite_eq_left (show Odd 3 by decide), hI]
    norm_num [qPochFin, gaussBinom]
  have hs :
      (((Nat.Partition.odds 20).filter (fun p =>
        ((Finset.Icc 1 20).filter (fun s =>
          IsFixedColumnHook p 3 s 3 ∧ partitionHookLength p s 3 = 5)).Nonempty)).card : ℚ) =
        coeff 20 sampleSeries := by
    convert h using 1
    dsimp only [sampleSeries]
    rw [← map_add, ← map_add]
    congr 1
    rw [PowerSeries.mul_inv_rev]
    ring
  exact hs.trans sampleSeries_coeff

/-- Odd partitions of twenty with a `4`-fixed hook of length six in column two. -/
public theorem even_column_count :
    (((Nat.Partition.odds 20).filter (fun p =>
      ((Finset.Icc 1 20).filter (fun s =>
        IsFixedColumnHook p 2 s 4 ∧ partitionHookLength p s 2 = 6)).Nonempty)).card : ℚ) = 12 := by
  have h := fixedColumnHook_hook_odd_genFun 20 2 6 4 (by decide) (by decide) (by norm_num)
  dsimp only at h
  have hI : (Finset.Icc 1 6).filter Even = {2, 4, 6} := by decide
  conv at h =>
    rhs
    rw [ite_eq_right (show ¬ Odd 2 by decide), hI]
    norm_num [qPochFin, gaussBinom]
  have hs :
      (((Nat.Partition.odds 20).filter (fun p =>
        ((Finset.Icc 1 20).filter (fun s =>
          IsFixedColumnHook p 2 s 4 ∧ partitionHookLength p s 2 = 6)).Nonempty)).card : ℚ) =
        coeff 20 sampleSeries := by
    convert h using 1
    dsimp only [sampleSeries]
    rw [← map_add, ← map_add]
    congr 1
    rw [PowerSeries.mul_inv_rev]
    ring
  exact hs.trans sampleSeries_coeff

end MathlibExtTest.Combinatorics.Enumerative.FixedColumnHooksFixedColumnHookHookOddGenFun
