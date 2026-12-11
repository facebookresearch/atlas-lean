/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RestrictedPlateauContinuedFraction
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Fibonacci counts and area at height two -/

open MetaMathlibExt Polynomial

private noncomputable abbrev A (n : ℕ) := restrictedSmoothPlateauAreaDist n 2
private noncomputable abbrev F := PowerSeries.mk A
local notation "u" => PowerSeries.X (R := ℤ[X])
local notation "q" => (X : ℤ[X])

private lemma cleared : (1 - PowerSeries.C (q ^ 2) * u - PowerSeries.C (q ^ 3) * u ^ 2) * F =
    PowerSeries.C (q ^ 2) * u := by
  let K := capacityContinuedFractionDen 1 2
  have hK : K * PowerSeries.invOfUnit K 1 = 1 := PowerSeries.mul_invOfUnit _ _
    (constantCoeff_capacityContinuedFractionDen 1 (by simp) 2)
  have hi : PowerSeries.invOfUnit (1 : PowerSeries ℤ[X]) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ[X]) 1 (by simp)
  have d : K = 1 - PowerSeries.C (q ^ 2) * u - PowerSeries.C (q ^ 3) * u ^ 2 := by
    simp [K, capacityContinuedFractionDen, hi]
  rw [← d, show F = PowerSeries.C (q ^ 2) * u * PowerSeries.invOfUnit K 1 from
    restrictedSmoothPlateauAreaDist_genFun 2 (by decide), mul_left_comm, hK, mul_one]

private lemma initial : A 0 = 0 ∧ A 1 = q ^ 2 := by
  have h₀ := congrArg PowerSeries.constantCoeff cleared
  have h₁ := congrArg (PowerSeries.coeff 1) cleared
  simp at h₀
  simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, F,
    PowerSeries.coeff_mk, h₀] at h₁
  exact ⟨h₀, by simpa using h₁⟩

private lemma recurrence (n : ℕ) : A (n + 2) = q ^ 2 * A (n + 1) + q ^ 3 * A n := by
  have h := congrArg (PowerSeries.coeff (n + 2)) cleared
  simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : 2 ≤ n + 2), Nat.add_sub_cancel, F, PowerSeries.coeff_mk,
    PowerSeries.coeff_X, ite_eq_right (by omega : n + 2 ≠ 1), mul_zero] at h
  linear_combination h

-- At q=1 this is an unweighted recurrence, not merely an agreement of initial terms.
example (n : ℕ) : (A n).eval 1 = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [initial.1]
  | one => simp [initial.2]
  | more n h₀ h₁ => rw [recurrence, eval_add, eval_mul, eval_mul, h₁, h₀, Nat.fib_add_two]; simp [add_comm]

example : A 6 = q ^ 12 + 4 * q ^ 11 + 3 * q ^ 10 := by
  rw [recurrence 4, recurrence 3, recurrence 2, recurrence 1, recurrence 0, initial.1, initial.2]
  ring

-- One more level of the continued fraction: clear both denominators at height three.
example : ((1 - PowerSeries.C (q ^ 3) * u) *
    (1 - PowerSeries.C (q ^ 2) * u - PowerSeries.C (q ^ 3) * u ^ 2) -
    PowerSeries.C (q ^ 5) * u ^ 2) *
    (PowerSeries.mk (fun m ↦ restrictedSmoothPlateauAreaDist m 3)) =
    PowerSeries.C (q ^ 3) * u * (1 - PowerSeries.C (q ^ 2) * u - PowerSeries.C (q ^ 3) * u ^ 2) := by
  let K := capacityContinuedFractionDen 1 2
  let J := capacityContinuedFractionDen 1 3
  have hi : PowerSeries.invOfUnit (1 : PowerSeries ℤ[X]) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ[X]) 1 (by simp)
  have dk : K = 1 - PowerSeries.C (q ^ 2) * u - PowerSeries.C (q ^ 3) * u ^ 2 := by
    simp [K, capacityContinuedFractionDen, hi]
  have hk : K * PowerSeries.invOfUnit K 1 = 1 := PowerSeries.mul_invOfUnit _ _
    (constantCoeff_capacityContinuedFractionDen 1 (by simp) 2)
  have hj : J * PowerSeries.invOfUnit J 1 = 1 := PowerSeries.mul_invOfUnit _ _
    (constantCoeff_capacityContinuedFractionDen 1 (by simp) 3)
  have step : J = 1 - PowerSeries.C (q ^ 3) * u -
      PowerSeries.C (q ^ 5) * u ^ 2 * PowerSeries.invOfUnit K 1 := rfl
  rw [← dk, restrictedSmoothPlateauAreaDist_genFun 3 (by decide)]
  change _ * (PowerSeries.C (q ^ 3) * u * PowerSeries.invOfUnit J 1) = _
  have cancel : (1 - PowerSeries.C (q ^ 3) * u) * K - PowerSeries.C (q ^ 5) * u ^ 2 = K * J := by
    rw [step]; linear_combination PowerSeries.C (q ^ 5) * u ^ 2 * hk
  rw [cancel]; linear_combination K * PowerSeries.C (q ^ 3) * u * hj
