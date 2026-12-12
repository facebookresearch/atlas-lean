/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.StrictLyapunovMatrix
import Mathlib.Algebra.Order.Star.Real

open Matrix MathlibExt.Analysis.ODE

-- A unit clearance has room for the strict rate 1/2, but not for the endpoint rate 1.
private abbrev I₁ := (1 : Matrix (Fin 1) (Fin 1) ℝ)

example : (-((-I₁)ᵀ * I₁ + I₁ * (-I₁) + (2 * (1 / 2 : ℝ)) • I₁)).PosDef := by
  rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num]
  convert (Matrix.PosDef.one : I₁.PosDef) using 1
  simp only [I₁, Matrix.transpose_neg, Matrix.transpose_one, mul_one, one_mul, one_smul]
  abel

example : ¬ (-((-I₁)ᵀ * I₁ + I₁ * (-I₁) + (2 * (1 : ℝ)) • I₁)).PosDef := by
  have hm : -((-I₁)ᵀ * I₁ + I₁ * (-I₁) + (2 * (1 : ℝ)) • I₁) = 0 := by
    simp only [mul_one, two_smul, I₁, Matrix.transpose_neg, Matrix.transpose_one, one_mul]
    abel
  rw [hm]
  intro h
  have hn : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun hz => one_ne_zero (congrFun hz 0)
  simpa using h.dotProduct_mulVec_pos hn
