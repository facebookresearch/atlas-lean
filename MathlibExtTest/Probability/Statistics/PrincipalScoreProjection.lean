/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.PrincipalScoreProjection
import Mathlib.Tactic.NormNum

/-!
# Centering and mixed principal component scores
-/

@[expose] public section

open Matrix MathlibExt.Probability.Statistics.PCA

private def observations : Matrix (Fin 3) (Fin 2) ℝ := ![![2, 6], ![4, 4], ![6, 8]]

-- Nonzero column means and distinct directions: the cross moment is not a variance.
example : (scores observations ![1, 0] ⬝ᵥ scores observations ![0, 1]) / 2 = 2 := by
  norm_num [scores, center, colMean, Matrix.mulVec, dotProduct, observations, Fin.sum_univ_succ]

-- Even for a repeated eigenvalue, two different principal axes have uncorrelated scores.
example (X : Matrix (Fin 3) (Fin 2) ℝ) :
    let v := orderedEigenbasis (sampleCov_isHermitian X)
    scores X (v 0) ⬝ᵥ scores X (v 1) = 0 := by
  have h := sampleCrossMoment_eigenScores X (0 : Fin 2) 1
  norm_num at h
  simpa using h
