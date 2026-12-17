/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.QuadraticForms.FiniteFieldTernary
import Mathlib.Data.ZMod.Basic

-- `x ^ 2 + y ^ 2 + z ^ 2 = 0` has the nontrivial zero `(1, 1, 1)` over `ZMod 3`.
example : (1 : ZMod 3) ^ 2 + 1 ^ 2 + 1 ^ 2 = 0 := by decide

-- Over `ZMod 7`, `x ^ 2 + y ^ 2 + z ^ 2 = 0` has a nontrivial zero.
example : ∃ x y z : ZMod 7, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧
    1 * x ^ 2 + 1 * y ^ 2 + 1 * z ^ 2 = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact FiniteField.exists_mul_sq_add_mul_sq_add_mul_sq_eq_zero
    (by rw [ZMod.ringChar_zmod_n]; norm_num) 1 1 1

-- The sum of three squares on `ZMod 7 ^ 3` is isotropic.
example : ¬ (QuadraticMap.weightedSumSquares (ZMod 7) (fun _ : Fin 3 => (1 : ZMod 7)) :
    QuadraticForm (ZMod 7) (Fin 3 → ZMod 7)).Anisotropic := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact QuadraticForm.not_anisotropic_of_finrank_eq_three
    (by rw [ZMod.ringChar_zmod_n]; norm_num) _ (by simp)
