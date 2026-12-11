/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FixedPoint.BoundaryDefect
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Translated intervals, the exact coverage threshold, and dimension zero -/

open Set Metric MathlibExt.Topology.BoundaryDefect

namespace MathlibExtTest.BoundaryDefect

-- On [2,8], the constant map to 8 must attain distance 6 at its antipode 2.
example : ∃ x : closedBall (5 : ℝ) 3, (x : ℝ) = 2 ∧ dist (8 : ℝ) x = 6 := by
  let f : closedBall (5 : ℝ) 3 → sphere (5 : ℝ) 3 := fun _ =>
    ⟨8, by norm_num [mem_sphere, Real.dist_eq]⟩
  obtain ⟨⟨x, _, hx⟩, maxError⟩ := antipode_and_max_boundary_error (by norm_num) f continuous_const
  change (8 : ℝ) = 5 - (x - 5) at hx
  have left : (x : ℝ) = 2 := by linarith
  exact ⟨x, left, by norm_num [left, Real.dist_eq]⟩

-- With endpoint error at most 1, every continuous map covers [3,7]; radius 2 is optimal.
example {s : ℝ} (hs : 0 ≤ s) :
    (∀ f : closedBall (5 : ℝ) 3 → ℝ, Continuous f →
      (∀ x : closedBall (5 : ℝ) 3, (x : ℝ) ∈ sphere 5 3 → dist (f x) x ≤ 1) →
      closedBall 5 s ⊆ Set.range f) ↔ s ≤ 2 := by
  simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
    universal_coverage_iff (5 : ℝ) (r := 3) (δ := 1) (by norm_num) (by norm_num) hs

-- At error equal to the radius the center is still attained; compare a strictly larger error.
example : (∀ f : closedBall (5 : ℝ) 3 → ℝ, Continuous f →
    (∀ x : closedBall (5 : ℝ) 3, (x : ℝ) ∈ sphere 5 3 → dist (f x) x ≤ 3) → 5 ∈ range f) ∧
    ¬ (∀ f : closedBall (5 : ℝ) 3 → ℝ, Continuous f →
    (∀ x : closedBall (5 : ℝ) 3, (x : ℝ) ∈ sphere 5 3 → dist (f x) x ≤ 4) → 5 ∈ range f) := by
  constructor
  · intro f hf err
    apply closedBall_subset_range_of_boundary_error (by norm_num : (0 : ℝ) < 3) f hf err
    simp
  · simpa using (universal_coverage_iff (5 : ℝ) (r := 3) (δ := 4) (s := 0)
      (by norm_num) (by norm_num) le_rfl).not.mpr (by norm_num)

-- In dimension zero there is not even a set map to a positive-radius sphere, but the
-- radius-zero level sphere is a singleton and really admits a boundary-fixing map.
private abbrev Z := EuclideanSpace ℝ (Fin 0)

example (c : Z) : IsEmpty (closedBall c 2 → sphere c 2) ∧
    ∃ f : closedBall c 0 → sphere c 0, Continuous f ∧
      ∀ x : closedBall c 0, (x : Z) ∈ sphere c 0 → (f x : Z) = x := by
  refine ⟨⟨fun f => ?_⟩, (retraction_iff_radius_zero (c := c) le_rfl).mpr rfl⟩
  let y := f ⟨c, mem_closedBall_self (by norm_num)⟩
  have hy := mem_sphere.mp y.2
  rw [Subsingleton.elim (y : Z) c, dist_self] at hy; norm_num at hy

end MathlibExtTest.BoundaryDefect
