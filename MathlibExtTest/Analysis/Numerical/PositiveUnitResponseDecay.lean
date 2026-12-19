/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.PositiveUnitResponseDecay
import Mathlib.Tactic.NormNum

private noncomputable def transfer : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) where
  toFun u i := if i then 2 * u false else 0
  map_add' u v := by
    funext i
    cases i <;> simp [Pi.add_apply, mul_add]
  map_smul' c u := by
    funext i
    cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

private noncomputable def timeMap (k : ℕ) : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) :=
  if k = 0 then LinearMap.id else transfer

private theorem timeMap_nonnegative (k : ℕ) (u : Bool → ℝ) (hu : 0 ≤ u) :
    0 ≤ timeMap k u := by
  intro i
  by_cases h : k = 0
  · simpa [timeMap, h] using hu i
  · cases i
    · simp [timeMap, h, transfer]
    · simpa [timeMap, h, transfer] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hu false)

private noncomputable def unitResponse : ℕ → Bool → ℝ
  | 0 => 0
  | k + 1 => fun i ↦ if k = 0 then 1 else if i then 3 else 1

private theorem unitResponse_step (k : ℕ) :
    unitResponse (k + 1) = timeMap k (unitResponse k) + (fun _ ↦ 1) := by
  funext i
  cases k with
  | zero => simp [unitResponse, timeMap, Pi.add_apply]
  | succ k => cases k <;> cases i <;> norm_num [unitResponse, timeMap, transfer, Pi.add_apply]

private theorem unitResponse_bounded (k : ℕ) (i : Bool) : unitResponse k i ≤ 3 := by
  cases k with
  | zero => norm_num [unitResponse]
  | succ k => cases k <;> cases i <;> norm_num [unitResponse]

private noncomputable def signedOrbit : ℕ → Bool → ℝ
  | 0 => fun i ↦ if i then 0 else -1
  | k + 1 => timeMap k (signedOrbit k)

-- Transfer from the first coordinate amplifies the signed state in one step.
example : |signedOrbit 2 true| = 2 := by
  norm_num [signedOrbit, timeMap, transfer]

example (n : ℕ) (i : Bool) : |signedOrbit (1 + n) i| ≤ (2 / 3 : ℝ) ^ n * 3 := by
  have initial (j : Bool) : |signedOrbit 1 j| ≤ 1 := by
    cases j <;> norm_num [signedOrbit, timeMap]
  have h := abs_le_geometric_of_bounded_positive_unit_response timeMap unitResponse signedOrbit
    timeMap_nonnegative rfl unitResponse_step (fun _ ↦ rfl) (show (1 : ℝ) ≤ 3 by norm_num)
    (by norm_num) unitResponse_bounded 1 (Nat.succ_pos 0) initial n i
  have rate : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  simpa only [rate, one_mul] using h
