/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.MeanSquareDistance

open Matrix MeasureTheory

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- Autissier's Lemme 2.2: `∫_{[0,1]^g} ψ_Y(x)² dx ≥ μ(Y)² / 3` for the Lebesgue measure.
example (hY : Y.PosDef) :
    hY.inhomogeneousMinimum ^ 2 / 3 ≤
      ∫ x in Set.Icc (0 : Fin g → ℝ) 1, hY.intLatticeDist x ^ 2 :=
  hY.inhomogeneousMinimum_sq_div_three_le_integral

-- The same with `μ(Y)²` alone on the left.
example (hY : Y.PosDef) :
    hY.inhomogeneousMinimum ^ 2 ≤
      3 * ∫ x in Set.Icc (0 : Fin g → ℝ) 1, hY.intLatticeDist x ^ 2 := by
  have h := hY.inhomogeneousMinimum_sq_div_three_le_integral
  linarith

-- `F = [0, 1]^g` is the product of the unit intervals.
example : Set.Icc (0 : Fin g → ℝ) 1 = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 :=
  (Set.pi_univ_Icc _ _).symm
