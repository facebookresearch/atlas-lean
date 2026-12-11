/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466

/-!
# Non-degenerate configurations for Erdős Problem 466

We apply `MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466Wanted.nearIntegerDistancePointsUnbounded_holds` for [Erdős Problem 466](https://www.erdosproblems.com/466)
to obtain at least three points in some closed disc of every sufficiently large radius, together
with distinct points whose distance has the same fixed positive separation from the nearest integer.

Source: T. F. Bloom, Erdős Problems, Problem #466, https://www.erdosproblems.com/466.
-/

namespace MathlibExtTest.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466

open MathlibExt.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466Wanted
open MathlibExt.NumberTheory.NearIntegerDistancePointsShared

example : ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), IsNearIntegerAvoiding X δ P ∧ 3 ≤ P.card ∧
      ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ δ ≤ MetaMathlibExt.distToNearestInt (dist p q) := by
  obtain ⟨δ, hδ, h⟩ := nearIntegerDistancePointsUnbounded_holds
  obtain ⟨X₀, hX₀⟩ := h 3
  refine ⟨δ, hδ, X₀, ?_⟩
  intro X hX
  obtain ⟨P, hP, hcard⟩ := hX₀ X hX
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) hcard)
  exact ⟨P, hP, hcard, p, hp, q, hq, hpq, hP.2 p hp q hq hpq⟩

end MathlibExtTest.NumberTheory.NearIntegerDistancePointsUnboundedErdosProblem466
