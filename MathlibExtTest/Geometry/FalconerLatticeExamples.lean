/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.FalconerLatticeExamples

/-! # Regression checks for Falconer's lattice examples -/

open MeasureTheory
open scoped ENNReal

namespace FalconerDistanceSetWanted

-- This checks the reducible proposition's full signature, including both equalities.
example : falconer1985LatticeExamples =
    (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ≥0∞, s ≤ (d : ℝ≥0∞) / 2 →
      ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E ∧
        dimH E = s ∧ volume (FalconerDistanceSet.distanceSet E) = 0) := rfl

example : ∃ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E ∧
    dimH E = 0 ∧ volume (FalconerDistanceSet.distanceSet E) = 0 :=
  falconer1985LatticeExamples_holds 2 (by decide) 0 bot_le

example : ∃ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E ∧
    dimH E = (1 : ℝ≥0∞) / 2 ∧ volume (FalconerDistanceSet.distanceSet E) = 0 :=
  falconer1985LatticeExamples_holds 2 (by decide) ((1 : ℝ≥0∞) / 2)
    (ENNReal.div_le_div_right (by norm_num) 2)

-- The odd-dimensional endpoint is fractional and tests the exact bound, not a strict one.
example : ∃ E : Set (EuclideanSpace ℝ (Fin 3)), IsCompact E ∧
    dimH E = (3 : ℝ≥0∞) / 2 ∧ volume (FalconerDistanceSet.distanceSet E) = 0 :=
  falconer1985LatticeExamples_holds 3 (by decide) ((3 : ℝ≥0∞) / 2) le_rfl

end FalconerDistanceSetWanted
