/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069

namespace MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted

/-- The empty point set has no rich lines. -/
example (k : ℕ) : richLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) k = ∅ := by
  ext L
  simp [richLines]

/-- The bound holds for the empty point set with any constant. -/
example (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ((richLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) k).ncard : ℝ) ≤
      C * ((∅ : Finset (EuclideanSpace ℝ (Fin 2))).card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  have h : richLines (∅ : Finset (EuclideanSpace ℝ (Fin 2))) k = ∅ := by
    ext L
    simp [richLines]
  rw [h]
  simp

/-- The resolved statement is available under its name. -/
example : richLinesBound := richLinesBound_holds

/-- Unfolding the resolved statement: a uniform constant for all point sets and `2 ≤ k ≤ √n`. -/
example : ∃ C : ℝ, ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ), 2 ≤ k →
    (k : ℝ) ≤ Real.sqrt P.card → ((richLines P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 :=
  richLinesBound_holds

end MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted
