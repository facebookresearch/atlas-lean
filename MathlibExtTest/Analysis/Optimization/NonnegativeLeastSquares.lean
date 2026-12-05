/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Optimization.NonnegativeLeastSquares
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Tests for nonnegative least squares -/

namespace MathlibExtTest.Analysis.Optimization.NonnegativeLeastSquares

open MathlibExt.Analysis.Optimization.NonnegativeLeastSquares Matrix

-- A (3,4) residual has length squared 25, not the squared maximum norm 16.
private theorem euclideanResidual :
    residualNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 4] 0 ^ 2 = 25 := by
  rw [residualNorm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num

-- The rectangular design [1 1] admits two different feasible exact fits to the target 2.
private theorem rectangularExactFits :
    IsSolution (of ![![1, 1]]) ![2] ![0, 2] ∧
      IsSolution (of ![![1, 1]]) ![2] ![2, 0] := by
  constructor <;> apply isSolution_of_exact
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num
  · funext i
    fin_cases i
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]

-- For the identity design and target (−3,4), the best feasible vector is (0,4), with residual
-- length three. The unconstrained exact fit is not feasible.
private theorem constrainedOptimum : IsSolution (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-3, 4] ![0, 4] ∧
    ¬ IsSolution (1 : Matrix (Fin 2) (Fin 2) ℝ) ![-3, 4] ![-3, 4] := by
  constructor
  · refine ⟨fun i ↦ ?_, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    · fin_cases i <;> norm_num
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_mulVec, Pi.sub_apply]
      norm_num
      have hy₀ : 0 ≤ y 0 := hy 0
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 - 4)]
  · intro h
    have h₀ := h.1 0
    norm_num at h₀

-- Zero is feasible but loses to the exact fit for the nonzero target (3,4).
private theorem feasibleNotOptimal : ¬ IsSolution (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 4] 0 := by
  intro h
  have hpos : (0 : Fin 2 → ℝ) ≤ ![3, 4] := by intro i; fin_cases i <;> norm_num
  have hle := isMinOn_iff.mp h.2 ![3, 4] hpos
  simp [residualNorm] at hle

end MathlibExtTest.Analysis.Optimization.NonnegativeLeastSquares
