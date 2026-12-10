/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialFixedPoints

/-!
# Regression tests for printed Jordan quintic nonconvergence
-/

open Filter Function Matrix
open scoped Topology

-- A wide nonzero matrix with a nonzero entry off the diagonal.
example :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![0, 0, 2; 0, 0, 0]
    ¬ Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarPrintedJordanQuintic)^[k] X) atTop
      (𝓝 X.polarFactor) := by
  intro X
  apply polarPrintedJordanQuintic_iterate_not_tendsto_polarFactor X
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 3) ℝ => A 0 2) h
  norm_num [X] at he

-- A nonzero singular square matrix.
example :
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
    ¬ Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarPrintedJordanQuintic)^[k] X) atTop
      (𝓝 X.polarFactor) := by
  intro X
  apply polarPrintedJordanQuintic_iterate_not_tendsto_polarFactor X
  intro h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  norm_num [X] at he
