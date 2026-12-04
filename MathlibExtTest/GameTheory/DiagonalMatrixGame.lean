/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DiagonalMatrixGame

/-! # Checks for a certified two-by-two zero-sum game -/

open MathlibExt.GameTheory MathlibExt.GameTheory.DiagonalMatrixGame
open Convexity Matrix

-- A uniform row and column pair is not a Nash equilibrium for this payoff matrix.
example : ¬ LemkeHowsonWanted.IsBimatrixNash payoff (-payoff)
    (TwoByTwo.firstProbEquiv.symm ⟨1 / 2, by constructor <;> norm_num⟩)
    (TwoByTwo.firstProbEquiv.symm ⟨1 / 2, by constructor <;> norm_num⟩) := by
  rw [DiagonalMatrixGame.isBimatrixNash_iff]
  norm_num

-- In the same numerical table with two maximizers, the top-left cell is now an equilibrium.
example : LemkeHowsonWanted.IsBimatrixNash payoff payoff (StdSimplex.single 0)
    (StdSimplex.single 0) := by
  apply (TwoByTwo.isBimatrixNash_iff payoff payoff _ _).2
  norm_num [TwoByTwo.rowGap, TwoByTwo.colGap, payoff, Matrix.of_apply, StdSimplex.weights_single]

-- Subtracting one from every entry preserves the mixes and shifts their certificate to -1/3.
-- The signed split is essential for this negative value.
example : let shifted := payoff - Matrix.of (fun _ _ => (1 : ℝ))
    let z := ZeroSumLP.splitLift mix.weights (-(1 / 3))
    ZeroSumLP.IsRowLPFeasible shifted z ∧ ZeroSumLP.IsColLPFeasible shifted z := by
  dsimp only
  constructor
  · apply ZeroSumLP.isRowLPFeasible_splitLift
    intro j
    fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, payoff, Matrix.of_apply]
  · apply ZeroSumLP.isColLPFeasible_splitLift
    intro i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, payoff, Matrix.of_apply]
