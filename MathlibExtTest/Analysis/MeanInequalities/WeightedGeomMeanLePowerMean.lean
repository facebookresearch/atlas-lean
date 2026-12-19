/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.MeanInequalities.WeightedGeomMeanLePowerMean

/-!
# Tests for the weighted geometric and power means

With `r = 2` the statement compares the weighted geometric mean with the weighted quadratic mean.
-/

namespace MathlibExtTest.Analysis.MeanInequalities.WeightedGeomMeanLePowerMean

open MetaMathlibExt

example {n : ℕ} (θ u : Fin n → ℝ) (hθ : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1)
    (hu : ∀ i, 0 < u i) : ∏ i, u i ^ θ i ≤ (∑ i, θ i * u i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
  prod_rpow_le_sum_mul_rpow_rpow_inv θ u hθ hsum hu (by norm_num)

end MathlibExtTest.Analysis.MeanInequalities.WeightedGeomMeanLePowerMean
