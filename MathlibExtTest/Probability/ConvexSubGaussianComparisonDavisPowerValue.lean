/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerValue
import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpUpper

/-!
# Tests for the Davis–Power value of the comparison constant

The comparison constant equals `c0 ^ 2`, so it is finite with real value `c0 ^ 2`, and it is the
least admissible variance factor: the infimum that defines it is attained.
-/

open MathlibExt.Probability.ConvexSubGaussianComparison
open MathlibExt.Probability.ConvexSubGaussianComparisonWanted
open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

namespace MathlibExtTest.Probability.ConvexSubGaussianComparisonDavisPowerValue

-- The theorem, as stated.
example : comparisonConstant = ENNReal.ofReal (davisPowerC0 ^ 2) :=
  comparisonConstant_eq_davisPowerC0_sq

-- The comparison constant is finite, and its real value is `c0 ^ 2`.
example : comparisonConstant ≠ ⊤ ∧ comparisonConstant.toReal = davisPowerC0 ^ 2 := by
  rw [comparisonConstant_eq_davisPowerC0_sq, ENNReal.toReal_ofReal (sq_nonneg _)]
  exact ⟨ENNReal.ofReal_ne_top, rfl⟩

-- The comparison constant is the least admissible variance factor: the infimum is attained.
example : IsLeast {C : ENNReal | IsAdmissibleConstant C} comparisonConstant := by
  refine ⟨?_, fun C hC => comparisonConstant_le_of_isAdmissibleConstant hC⟩
  rw [comparisonConstant_eq_davisPowerC0_sq]
  exact davisPowerSharpUpper

end MathlibExtTest.Probability.ConvexSubGaussianComparisonDavisPowerValue
