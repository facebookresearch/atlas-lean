/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GrowthComparison
import Mathlib.Tactic.NormNum

/-! Quasi-domination is directional, and the floor and ceiling lifts need not coincide. -/

open scoped NNReal
open GrowthComparison

namespace GrowthComparisonTest

private def constantOne : GrowthFunction := ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩⟩
private def identity : GrowthFunction := ⟨OrderHom.id⟩

-- The constant function is below the identity in the quotient order.
example : growthType constantOne ≤ growthType identity := by
  apply toAntisymmetrization_le_toAntisymmetrization_iff.2
  refine ⟨1, 1, one_pos, one_pos, fun r ↦ ?_⟩
  change (1 : ℝ≥0) ≤ 1 * (1 * r + 1) + 1
  exact le_add_of_nonneg_left zero_le

-- The reverse comparison fails for every choice of scale and shift.
example : ¬ growthType identity ≤ growthType constantOne := by
  intro h
  obtain ⟨c, b, _, _, hb⟩ := toAntisymmetrization_le_toAntisymmetrization_iff.1 h
  have h' := hb (c + b + 1)
  change c + b + 1 ≤ c * 1 + b at h'
  rw [mul_one] at h'
  exact (not_le_of_gt (lt_add_of_pos_right (c + b) one_pos)) h'

-- The rounding convention matters at a nonintegral radius.
example : ofNatCeil (OrderHom.id : ℕ →o ℕ) (1 / 2) = 1 := by
  change (↑⌈(((1 / 2 : ℝ≥0) : ℝ))⌉₊ : ℝ≥0) = 1
  have h : ⌈(((1 / 2 : ℝ≥0) : ℝ))⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num : (1 : ℕ) ≠ 0)]
    norm_num
  rw [h, Nat.cast_one]

example : ofNatFloor (OrderHom.id : ℕ →o ℕ) (1 / 2) = 0 := by
  change (↑⌊(((1 / 2 : ℝ≥0) : ℝ))⌋₊ : ℝ≥0) = 0
  have h : ⌊(((1 / 2 : ℝ≥0) : ℝ))⌋₊ = 0 := by
    apply Nat.floor_eq_zero.mpr
    norm_num
  rw [h, Nat.cast_zero]

example : growthType (ofNatCeil (OrderHom.id : ℕ →o ℕ)) =
    growthType (ofNatFloor (OrderHom.id : ℕ →o ℕ)) :=
  (toAntisymmetrization_eq (· ≤ ·) _ _).2 (ofNatCeil_quasiEquivalent_ofNatFloor _)

end GrowthComparisonTest
