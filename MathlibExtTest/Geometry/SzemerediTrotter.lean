/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SzemerediTrotter

namespace MathlibExt.Geometry.SzemerediTrotter

open Classical in
/-- With no lines there are no incidences, so the bound is the trivial `0 ≤ C * |P|`. -/
example (C : ℝ) (hC : 0 < C) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ((((P ×ˢ (∅ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))).filter
      fun x => x.1 ∈ x.2).card : ℕ) : ℝ) ≤
      C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * ((∅ : Finset (AffineSubspace ℝ
        (EuclideanSpace ℝ (Fin 2)))).card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) + 0) := by
  simp only [Finset.product_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
    Finset.card_empty]
  positivity

open Classical in
/-- The Szemerédi–Trotter theorem is available under its name. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
    (∀ ℓ ∈ L, ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2), p₁ ≠ p₂ ∧ ℓ = line[ℝ, p₁, p₂]) →
    ((((P ×ˢ L).filter fun x => x.1 ∈ x.2).card : ℕ) : ℝ) ≤
      C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + (P.card : ℝ) +
        (L.card : ℝ)) := by
  classical
  exact szemerediTrotter

/-- The coordinates of the point `(1, 2)` of the plane are the pair `(1, 2)`. -/
example : IncidenceAlgebra.planeCoordinates !₂[(1 : ℝ), 2] = (1, 2) := by
  simp [IncidenceAlgebra.planeCoordinates]

/-- With no lines, the straight-line drawing of the incidence graph of any finite set of points has
no crossings. -/
example (P : Finset IncidenceAlgebra.Plane) :
    (IncidenceAlgebra.planeIncidenceDrawing P ∅ (by simp)).numCrossings = 0 := by
  simpa using IncidenceAlgebra.planeIncidenceDrawing_numCrossings_le P ∅ (by simp)

end MathlibExt.Geometry.SzemerediTrotter
