/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.NearIntegerDistancePointsSharedDefs

namespace MathlibExt.NumberTheory.NearIntegerDistancePointsShared

open MetaMathlibExt (distToNearestInt)

/-- The definition unfolds to its two clauses. -/
example (X δ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsNearIntegerAvoiding X δ P =
      ((∃ c : EuclideanSpace ℝ (Fin 2), ∀ p ∈ P, dist p c ≤ X) ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ distToNearestInt (dist p q)) := rfl

/-- The empty configuration is well formed for any radius and threshold. -/
example (X δ : ℝ) : IsNearIntegerAvoiding X δ (∅ : Finset (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, by simp⟩, by simp⟩

/-- A single point at the origin lies in the unit disc and has no pairs to check. -/
example (δ : ℝ) : IsNearIntegerAvoiding 1 δ ({0} : Finset (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, by simp⟩, by simp⟩

/-- A single point lies in a disc of radius zero around itself. -/
example (δ : ℝ) : IsNearIntegerAvoiding 0 δ ({0} : Finset (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, by simp⟩, by simp⟩

/-- Malformed: no point lies in a disc of negative radius. -/
example (δ : ℝ) : ¬ IsNearIntegerAvoiding (-1) δ ({0} : Finset (EuclideanSpace ℝ (Fin 2))) :=
  fun ⟨⟨c, h⟩, _⟩ =>
    absurd (h 0 (by simp)) (not_le.mpr (lt_of_lt_of_le (by norm_num) dist_nonneg))

end MathlibExt.NumberTheory.NearIntegerDistancePointsShared
