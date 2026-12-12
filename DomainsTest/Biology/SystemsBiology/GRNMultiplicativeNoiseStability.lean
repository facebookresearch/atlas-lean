/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.GRNMultiplicativeNoiseStability
import Mathlib.Algebra.Order.Star.Real

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Matrix

-- With drift −2I and fluctuation 2I the nonzero noise term exactly exhausts the margin.
example {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let A : Matrix ι ι ℝ := 1 + 1
    StableInProbabilityAtZero μ (SolvesRankOneMartingaleProblem ((-A) *ᵥ ·) (A *ᵥ ·) F μ) := by
  dsimp only
  apply RegulatoryNetwork.linear_stableInProbabilityAtZero F μ _ _ 1 Matrix.PosDef.one
  have h : (-(1 + 1) + -(1 + 1) + (1 + 1) * (1 + 1) : Matrix ι ι ℝ) = 0 := by
    simp only [Matrix.add_mul, Matrix.one_mul]
    abel
  simpa only [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, h, neg_zero] using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℝ).PosSemidef)

-- Turning off the restoring drift while retaining unit noise fails the certificate.
example : ¬ (-(0 + 0 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 * 1)).PosSemidef := by
  intro h
  have h00 := h.diag_nonneg (i := (0 : Fin 1))
  norm_num at h00
