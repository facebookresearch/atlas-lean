/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianMatrixNormLower
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open InformationTheory ProbabilityTheory MeasureTheory

-- Perfect dependence: all nine entries are the SAME normal random variable.
-- The column bound still gives three times the mean absolute entry.
example :
    3 * Real.sqrt (2 / Real.pi) ≤
      ∫ z : ℝ, ‖(Matrix.toEuclideanLin
        (Matrix.of fun (_ : Fin 9) (_ : Fin 1) => z)).toContinuousLinearMap‖
          ∂gaussianReal 0 1 := by
  have h := (gaussian_matrix_norm_lower (gaussianReal 0 1) (m := 9) (n := 1)
    (by decide) (by decide) (fun z _ _ => z)
    (fun _ _ => HasLaw.id (μ := gaussianReal 0 1))).2
  have hs : Real.sqrt (9 : ℝ) = 3 := by norm_num
  simpa [hs, mul_comm] using h

-- A genuinely iid wide matrix: the row, rather than the column, gives factor four.
example :
    let P := Measure.pi (fun _ : Fin 1 × Fin 16 => gaussianReal 0 1)
    4 * Real.sqrt (2 / Real.pi) ≤
      ∫ z : Fin 1 × Fin 16 → ℝ, ‖(Matrix.toEuclideanLin
        (Matrix.of fun i j => z (i, j))).toContinuousLinearMap‖ ∂P := by
  intro P
  let A := fun (z : Fin 1 × Fin 16 → ℝ) (i : Fin 1) (j : Fin 16) => z (i, j)
  have hA (i : Fin 1) (j : Fin 16) :
      HasLaw (fun z => A z i j) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin 1 × Fin 16 => gaussianReal 0 1) (i, j)).hasLaw
  have h := (gaussian_matrix_norm_lower P (m := 1) (n := 16)
    (by decide) (by decide) A hA).2
  have hs : Real.sqrt (16 : ℝ) = 4 := by norm_num
  simpa [A, hs, mul_comm] using h
