/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.CubeCovering
import MathlibExt.Geometry.Convex.IlluminationHomothetEquivalence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open ConvexCovering Set

-- The half-scale copies of [-1, 1] centered at -1/2 and 1/2 cover the entire interval.
example : Icc (-1 : ℝ) 1 ⊆
    (fun y : ℝ ↦ -1 / 2 + 1 / 2 * y) '' Icc (-1 : ℝ) 1 ∪
    (fun y : ℝ ↦ 1 / 2 + 1 / 2 * y) '' Icc (-1 : ℝ) 1 := by
  intro x hx
  rcases le_or_gt x 0 with h | h
  · exact Or.inl ⟨2 * x + 1, ⟨by linarith [hx.1], by linarith⟩, by linarith⟩
  · exact Or.inr ⟨2 * x - 1, ⟨by linarith, by linarith [hx.2]⟩, by linarith⟩

-- Unit steps from the endpoints, with opposite directions, land in the interior.
example : ∀ x ∈ frontier (Icc (-1 : ℝ) 1),
    ∃ v : ℝ, |v| = 1 ∧ x + v ∈ interior (Icc (-1 : ℝ) 1) := by
  rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), interior_Icc]
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨1, by norm_num, by norm_num [mem_Ioo]⟩
  · exact ⟨-1, by norm_num, by norm_num [mem_Ioo]⟩

-- On the three-dimensional cube, eight smaller copies suffice and seven cannot suffice.
example : CoveredBySmallerPositiveHomothets (coordinateCube 3) 8 :=
  (directionalHomothetFormulationsEquivalent 3 (by decide) _ (coordinateCube_isConvexBody 3) 8).mp
    ((directionalInteriorFormulationsEquivalent 3 (by decide) _ (coordinateCube_isConvexBody 3) 8).mpr
      coordinateCube_three_coveredByInteriorTranslates)

example : ¬ CoveredBySmallerPositiveHomothets (coordinateCube 3) 7 := by
  intro h
  have hIllum := (directionalHomothetFormulationsEquivalent 3 (by decide) _
    (coordinateCube_isConvexBody 3) 7).mpr h
  have hCover := (directionalInteriorFormulationsEquivalent 3 (by decide) _
    (coordinateCube_isConvexBody 3) 7).mp hIllum
  exact (by decide : ¬ 2 ^ 3 ≤ (7 : ℕ)) (coordinateCube_coveringCount_ge_two_pow hCover)
