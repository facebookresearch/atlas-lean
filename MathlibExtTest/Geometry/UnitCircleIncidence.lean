/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.UnitCircleIncidence

/-! # Tests for the incidence bound for points and unit circles -/

namespace MathlibExtTest.Geometry.UnitCircleIncidence

open MathlibExt.Geometry.UnitCircleIncidence MathlibExt.Geometry.UnitCircleIncidenceBoundWanted

open Classical in
-- Taking all incidences gives the bound for the full incidence count.
example : ∃ C : ℝ, 0 < C ∧ ∀ P Q : Finset (EuclideanSpace ℝ (Fin 2)),
    (((P.product Q).filter fun pair => dist pair.1 pair.2 = 1).card : ℝ) ≤
      C * ((P.card : ℝ) ^ ((2 : ℝ) / 3) * (Q.card : ℝ) ^ ((2 : ℝ) / 3) + P.card + Q.card) := by
  obtain ⟨C, hC, h⟩ := unit_circle_incidence_bound
  exact ⟨C, hC, fun P Q => h P Q _ subset_rfl⟩

-- With `t = 0` the rotated coordinates are the standard coordinates.
example (p : EuclideanSpace ℝ (Fin 2)) : rotatedCoords 0 p = (p 0, p 1) := by
  simp [rotatedCoords]

-- Rotated coordinates turn unit distances into points on unit circles.
example (t : ℝ) (p c : EuclideanSpace ℝ (Fin 2)) (h : dist p c = 1) :
    OnUnitCircle (rotatedCoords t c) (rotatedCoords t p) :=
  (onUnitCircle_rotatedCoords_iff t c p).mpr h

-- A set of points with distinct abscissae satisfies the incidence bound in coordinates with
-- constant `32`.
example (Q : Finset (ℝ × ℝ)) :
    ((({(0, 0), (1, 0)} ×ˢ Q : Finset ((ℝ × ℝ) × (ℝ × ℝ))).filter
      fun x => OnUnitCircle x.2 x.1).card : ℝ) ≤
      32 * ((({(0, 0), (1, 0)} : Finset (ℝ × ℝ)).card : ℝ) ^ ((2 : ℝ) / 3) *
        (Q.card : ℝ) ^ ((2 : ℝ) / 3) + (({(0, 0), (1, 0)} : Finset (ℝ × ℝ)).card : ℝ) +
        Q.card) := by
  classical
  convert card_incidences_le {(0, 0), (1, 0)} Q (by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all)

end MathlibExtTest.Geometry.UnitCircleIncidence
