/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussKuzminSymmetryReverseSymmetricOfEqGaussKuzminAtLength

/-! # Tests for reversal symmetry from agreement with the Gauss–Kuzmin measure -/

namespace MathlibExtTest.NumberTheory.GaussKuzminSymmetryReverseSymmetricOfEqGaussKuzminAtLength

open MetaMathlibExt MeasureTheory

-- Agreement at length three gives symmetry at length three for a non-palindrome.
example (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = 3 →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    μ (cfCylinder [1, 2, 3]) = μ (cfCylinder [3, 2, 1]) :=
  reverse_symmetric_of_eq_gaussKuzmin_at_length μ 3 (by decide) hμ [1, 2, 3] (by decide)
    (by decide)

-- Agreement at length three gives symmetry below length three for a non-palindrome.
example (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ a : List ℕ, (∀ x ∈ a, 0 < x) → a.length = 3 →
      μ (cfCylinder a) = ENNReal.ofReal (gaussKuzminMass a)) :
    μ (cfCylinder [1, 2]) = μ (cfCylinder [2, 1]) :=
  reverse_symmetric_of_eq_gaussKuzmin_at_length μ 3 (by decide) hμ [1, 2] (by decide)
    (by decide)

end MathlibExtTest.NumberTheory.GaussKuzminSymmetryReverseSymmetricOfEqGaussKuzminAtLength
