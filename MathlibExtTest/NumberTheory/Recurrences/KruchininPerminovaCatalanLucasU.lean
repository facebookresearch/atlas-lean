/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.KruchininPerminovaCatalanLucasU

open MetaMathlibExt PowerSeries
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

-- The square of a series has twice the paired products in degree three.
private theorem coeff_three_sq (T : PowerSeries ℚ) :
    coeff 3 (T ^ 2) = 2 * (constantCoeff T * coeff 3 T + coeff 1 T * coeff 2 T) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add,
    coeff_zero_eq_constantCoeff_apply]
  ring

-- For P = 1 and Q = -1, both sides have coefficient -40 at X³. Compute the left
-- side from C₀F₀ = 0, C₁F₁ = 1, C₂F₂ = 2, and the right from the square of S.
private theorem coeff_three_fibonacci_case (S : PowerSeries ℚ) (hS0 : constantCoeff S = 1)
    (hS : S ^ 2 = 1 - 4 * X - 16 * X ^ 2) :
    coeff 3 (5 * (1 - 2 * X * PowerSeries.mk
      (fun n => (catalan n : ℚ) * (lucasU fibonacciLucasParams n : ℚ))) ^ 2) = -40 ∧
    coeff 3 (2 * S + 4 * X + 3) = -40 := by
  constructor
  · rw [coeff_ofNat_mul, coeff_three_sq, mul_assoc (2 : PowerSeries ℚ)]
    norm_num [coeff_succ_X_mul, coeff_one, constantCoeff_X, lucasU_fibonacciLucasParams,
      catalan_one, catalan_two, Nat.fib_two]
  · have h1 := congrArg (coeff 1) hS
    have h2 := congrArg (coeff 2) hS
    have h3 := congrArg (coeff 3) hS
    norm_num [coeff_one_pow, hS0, coeff_one, coeff_X, coeff_X_pow] at h1
    rw [pow_two S, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply, hS0, coeff_one,
      coeff_X, coeff_X_pow] at h2
    have hs1 : coeff 1 S = -2 := by linear_combination h1 / 2
    have hs2 : coeff 2 S = -10 := by
      rw [hs1] at h2
      linear_combination h2 / 2
    rw [coeff_three_sq] at h3
    norm_num [hS0, hs1, hs2, coeff_one, coeff_X, coeff_X_pow] at h3
    have hs3 : coeff 3 S = -20 := by linear_combination h3
    have hc : coeff 3 (3 : PowerSeries ℚ) = 0 := by
      rw [← map_ofNat C 3]
      simp
    norm_num [hs3, hc, coeff_X]

-- Specialize the exported identity at nonzero discriminant and check its degree-three term.
example (S : PowerSeries ℚ) (hS0 : constantCoeff S = 1)
    (hS : S ^ 2 = 1 - 4 * X - 16 * X ^ 2) :
    let params : LucasSequenceParams := ⟨1, -1, by decide⟩
    coeff 3 (5 * (1 - 2 * X * PowerSeries.mk
      (fun n => (catalan n : ℚ) * (lucasU params n : ℚ))) ^ 2) = -40 := by
  let params : LucasSequenceParams := ⟨1, -1, by decide⟩
  have hS' : S ^ 2 = 1 - C (4 * (params.p : ℚ)) * X + C (16 * (params.q : ℚ)) * X ^ 2 := by
    rw [hS]
    norm_num [params, map_ofNat]; ring
  have hseries :
      5 * (1 - 2 * X * PowerSeries.mk
        (fun n => (catalan n : ℚ) * (lucasU params n : ℚ))) ^ 2 = 2 * S + 4 * X + 3 := by
    convert catalan_mul_lucasU_powerSeries params S hS0 hS' using 1 <;>
      norm_num [params, map_ofNat, sub_eq_add_neg]
  exact (congrArg (coeff 3) hseries).trans (coeff_three_fibonacci_case S hS0 hS).2

-- At P = 2 and Q = 1, S = 1 - 4X is the normalized inner root; both sides vanish.
example (F : PowerSeries ℚ) :
    constantCoeff (1 - 4 * (X : PowerSeries ℚ)) = 1 ∧
    (1 - 4 * X) ^ 2 = (1 - 8 * X + 16 * X ^ 2 : PowerSeries ℚ) ∧
    0 * (1 + 2 * X * F) ^ 2 = 0 ∧
    -2 * (1 - 4 * X) - 8 * X + 2 = (0 : PowerSeries ℚ) := by
  exact ⟨by simp, by ring, zero_mul _, by ring⟩

-- Apply the public theorem at the repeated root without a nonzero-discriminant hypothesis.
example :
    let params : LucasSequenceParams := ⟨2, 1, one_ne_zero⟩
    0 * (1 + 2 * X * PowerSeries.mk (fun n => (catalan n : ℚ) * (lucasU params n : ℚ))) ^ 2 =
      -2 * (1 - 4 * X) - 8 * X + 2 := by
  let params : LucasSequenceParams := ⟨2, 1, one_ne_zero⟩
  have hS0 : constantCoeff (1 - 4 * (X : PowerSeries ℚ)) = 1 := by simp
  have hS : (1 - 4 * (X : PowerSeries ℚ)) ^ 2 =
      1 - C (4 * (params.p : ℚ)) * X + C (16 * (params.q : ℚ)) * X ^ 2 := by
    norm_num [params, map_ofNat]
    ring
  convert catalan_mul_lucasU_powerSeries params (1 - 4 * X) hS0 hS using 1 <;>
    norm_num [params, map_ofNat]
