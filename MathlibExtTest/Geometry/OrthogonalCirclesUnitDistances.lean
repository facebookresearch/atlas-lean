/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OrthogonalCirclesUnitDistances

/-!
# Tests for unit-distance pairs from two orthogonal circles

Apply `MathlibExt.Geometry.OrthogonalCirclesUnitDistancesWanted.orthogonal_circles_unit_distances`
to four and five points, covering equal and unequal circle sizes. For five points,
also combine its lower bound with the upper bound on all unordered pairs.
-/

namespace MathlibExtTest.Geometry.OrthogonalCirclesUnitDistances

open MathlibExt.Geometry.OrthogonalCirclesUnitDistancesWanted

example : ∃ P : Finset (EuclideanSpace ℝ (Fin 4)), P.card = 4 ∧ 4 ≤ unitDistNum P := by
  simpa using orthogonal_circles_unit_distances 4 (by decide)

example : ∃ P : Finset (EuclideanSpace ℝ (Fin 4)),
    P.card = 5 ∧ 6 ≤ unitDistNum P ∧ unitDistNum P ≤ 10 := by
  obtain ⟨P, hcard, hdist⟩ := orthogonal_circles_unit_distances 5 (by decide)
  refine ⟨P, hcard, ?_, ?_⟩
  · simpa using hdist
  · simpa [hcard, Nat.choose] using unitDistNum_le_choose_two P

end MathlibExtTest.Geometry.OrthogonalCirclesUnitDistances
