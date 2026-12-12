/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.ScalarGLS
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for one-column GLS -/

open Matrix MathlibExt.Probability.Statistics.ScalarGLS

-- A nonconstant design, with a negative loading: the result is not a weighted average.
example : weights (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -2] ⬝ᵥ ![1, 3] = -1 := by
  norm_num [weights, dotProduct, Fin.sum_univ_two]

-- The nonsingular covariance does not rescue an unidentified (zero) design.
example (a : Fin 2 → ℝ) : weights (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ⬝ᵥ a = 0 := by
  simp [weights]
