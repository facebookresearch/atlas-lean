/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CarlitzTypeQPolynomialsExtendedCarlitzBetaEqTsum

/-!
# Tests for the series of the extended Carlitz $q$-Bernoulli numbers

Instances of `MetaMathlibExt.extendedCarlitzBeta_eq_tsum` at `q = 1/2` and `n = 2`, for
`r = 0` and `r = 1`, each rearranged to solve for a series.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.CarlitzTypeQPolynomialsExtendedCarlitzBetaEqTsum

open MetaMathlibExt

-- At `r = 0`, `q = 1/2` and `n = 2`, the series equals `(((1 - 1/2)^2)⁻¹ - β) / 2`.
example : ∑' k : ℕ, (1 / 2 : ℝ) ^ k * qBracket (1 / 2) k ^ (2 - 1) =
    ((((1 : ℝ) - 1 / 2) ^ 2)⁻¹ - extendedCarlitzBetaPoly (1 / 2) 0 2 0) / 2 := by
  have h := extendedCarlitzBeta_eq_tsum (1 / 2) (by norm_num) (by norm_num) 0 2 (by decide)
  rw [ite_eq_left rfl] at h
  linarith [h]

-- At `r = 1`, `q = 1/2` and `n = 2`, the first series in terms of the second.
example : ∑' k : ℕ, (1 / 2 : ℝ) ^ ((1 + 1) * k) * qBracket (1 / 2) k ^ (2 - 1) =
    ((((1 : ℕ) : ℝ) * (1 - 1 / 2) * (∑' k : ℕ, (1 / 2 : ℝ) ^ ((1 : ℕ) * k) * qBracket (1 / 2) k ^ 2)
      - extendedCarlitzBetaPoly (1 / 2) 1 2 0)) / 2 := by
  have h := extendedCarlitzBeta_eq_tsum (1 / 2) (by norm_num) (by norm_num) 1 2 (by decide)
  rw [ite_eq_right (by decide)] at h
  linarith [h]

end MathlibExtTest.Combinatorics.Enumerative.CarlitzTypeQPolynomialsExtendedCarlitzBetaEqTsum
