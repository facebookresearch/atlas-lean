/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnitDistanceUpperBound

/-! # Tests for the Spencer–Szemerédi–Trotter unit-distance bound -/

namespace MathlibExtTest.Combinatorics.UnitDistanceUpperBound

open MathlibExt.Combinatorics.UnitDistanceUpperBoundWanted.Combinatorics

-- The empty set has no unit-distance pairs.
example : unitDist (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = 0 := by
  have h := unitDistNum_le_choose_two (∅ : Finset (EuclideanSpace ℝ (Fin 2)))
  simpa using h

-- One constant bounds every finite set by `C * n ^ (4 / 3)`.
example : ∃ C : ℝ, 0 < C ∧ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    (unitDist P : ℝ) ≤ C * (P.card : ℝ) ^ ((4 : ℝ) / 3) :=
  unit_distance_upper_bound

-- The bound is nonnegative, so it never forces a negative count.
example (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ C : ℝ, 0 < C ∧ (unitDist P : ℝ) ≤ C * (P.card : ℝ) ^ ((4 : ℝ) / 3) ∧
      0 ≤ C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  obtain ⟨C, hC, h⟩ := unit_distance_upper_bound
  exact ⟨C, hC, h P, by positivity⟩

end MathlibExtTest.Combinatorics.UnitDistanceUpperBound
