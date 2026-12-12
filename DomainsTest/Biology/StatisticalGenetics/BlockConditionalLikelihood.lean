/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BlockConditionalLikelihood
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of marginal scores and the orthogonal-block counterexample -/

open Domains.Biology.StatisticalGenetics.BlockConditionalLikelihood Matrix

-- A nonsymmetric design distinguishes the normalized transpose from the design itself.
example : blockScore !![(1 : ℝ), 1; -1, 1] ![3, 1] = ![1, 2] := by
  ext i
  fin_cases i <;> norm_num [blockScore, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- Even for perfectly collinear markers the score is defined, with no LD inverse.
example : blockScore !![(1 : ℝ), -1; -1, 1] ![2, -2] = ![2, -2] := by
  ext i
  fin_cases i <;> norm_num [blockScore, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- In this realization the off-block effect is negative; it cancels in the first score.
example : let w := ![true, true, true, false]
    let y := OrthogonalBlocks.design w *ᵥ OrthogonalBlocks.effects w
    y 0 = -(1 / 5 : ℝ) ∧ blockScore (OrthogonalBlocks.design w) y 0 = 3 / 5 := by
  constructor
  · norm_num [OrthogonalBlocks.design, OrthogonalBlocks.effects, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  · exact ((OrthogonalBlocks.conditional_variance_counterexample.2.2.2.2.1 _).2.2.2.2).trans (by
      norm_num [OrthogonalBlocks.effects])
