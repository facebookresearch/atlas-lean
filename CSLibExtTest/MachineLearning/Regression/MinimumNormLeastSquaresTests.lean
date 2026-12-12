/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.MinimumNormLeastSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regressions for minimum-norm least squares -/

set_option autoImplicit false

namespace Cslib.MachineLearning.LeastSquares.Tests

open Matrix

private noncomputable def design : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
private noncomputable def response : Fin 2 → ℝ := ![3, 5]
private noncomputable def firstMinimizer : Fin 2 → ℝ := ![3, 0]

private theorem firstMinimizer_normal :
    designᵀ *ᵥ (design *ᵥ firstMinimizer) = designᵀ *ᵥ response := by
  funext i
  fin_cases i <;>
    norm_num [design, firstMinimizer, response, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The Moore–Penrose estimate has no larger Euclidean norm than a concrete least-squares minimizer
-- of a rank-deficient design.
example :
    ‖(WithLp.toLp 2 (minimumNormEstimator design response) : EuclideanSpace ℝ (Fin 2))‖ ≤
      ‖(WithLp.toLp 2 firstMinimizer : EuclideanSpace ℝ (Fin 2))‖ := by
  have hfirst : firstMinimizer ∈ rssMinimizers design response :=
    rss_le_of_normal firstMinimizer_normal
  exact (minimumNormEstimator_spec (by omega) (by omega) design response).1.2 _ hfirst

-- The estimator of a zero design is the zero coefficient vector, for every response.
example (y : Fin 2 → ℝ) :
    minimumNormEstimator (0 : Matrix (Fin 2) (Fin 3) ℝ) y = 0 := by
  simp [minimumNormEstimator]

end Cslib.MachineLearning.LeastSquares.Tests
