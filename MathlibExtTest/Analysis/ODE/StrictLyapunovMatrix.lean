/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.StrictLyapunovMatrix
import Mathlib.Tactic.FinCases

open Matrix MathlibExt.Analysis.ODE

-- A unit clearance has room for the strict rate 1/2, but not for the endpoint rate 1.
private abbrev I₁ := (1 : Matrix (Fin 1) (Fin 1) ℝ)

example : (-((-I₁)ᵀ * I₁ + I₁ * (-I₁) + (2 * (1 / 2 : ℝ)) • I₁)).PosDef := by
  convert (Matrix.PosDef.one : I₁.PosDef) using 1
  ext i j
  fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Matrix.one_apply]

example : ¬ (-((-I₁)ᵀ * I₁ + I₁ * (-I₁) + (2 * (1 : ℝ)) • I₁)).PosDef := by
  intro h
  have hp := h.dotProduct_mulVec_pos (x := (fun _ : Fin 1 => (1 : ℝ))) (by simp)
  norm_num [Matrix.mul_apply, Matrix.one_apply, dotProduct, Matrix.mulVec] at hp
