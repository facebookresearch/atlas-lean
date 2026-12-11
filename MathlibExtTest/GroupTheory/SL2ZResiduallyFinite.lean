/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SL2ZResiduallyFinite
import Mathlib.Tactic.FinCases

/-! Congruence reductions of a shear with upper-right entry `-2`. -/

namespace MathlibExt.GroupTheory

open Matrix.SpecialLinearGroup (map)
open scoped MatrixGroups

private def shear : SL(2, ℤ) := .mk !![1, -2; 0, 1] (by simp [Matrix.det_fin_two_of])

example : map (Int.castRingHom (ZMod 2)) shear = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

example : map (Int.castRingHom (ZMod 3)) shear ≠ 1 := by
  have h : (map (Int.castRingHom (ZMod 3)) shear) 0 1 ≠ (1 : SL(2, ZMod 3)) 0 1 := by decide
  exact fun heq ↦ h (congrArg (fun B : SL(2, ZMod 3) ↦ B 0 1) heq)

example : Finite SL(2, ZMod 3) := inferInstance

example : Group.ResiduallyFinite SL(2, ℤ) := sl2z_residually_finite_by_reduction.1

example : ∃ n : ℕ, 2 ≤ n ∧ Finite SL(2, ZMod n) ∧ map (Int.castRingHom (ZMod n)) shear ≠ 1 := by
  have h : shear 0 1 ≠ (1 : SL(2, ℤ)) 0 1 := by decide
  exact sl2z_residually_finite_by_reduction.2 shear
    (fun heq ↦ h (congrArg (fun B : SL(2, ℤ) ↦ B 0 1) heq))

end MathlibExt.GroupTheory
