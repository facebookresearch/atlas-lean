/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LocalSNPHeritability

open WantedExt.Biology.LocalSNPHeritabilityWanted

-- When `n = r` the estimator is taken to be `0`.
example {p : ℕ} (n : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) :
    heritabilityEstimator n n A b = 0 := by
  simp [heritabilityEstimator]

-- At full heritability the variance formula vanishes.
example (n p : ℕ) : heritabilityVariance n p 1 = 0 := by
  simp [heritabilityVariance]
