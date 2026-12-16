/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.BlaschkeSelection

/-!
# Tests for the Blaschke selection theorem

* The Minkowski-sum formula for the Hausdorff distance gives `1` for the points `0` and `1` of the
  line.
* For the constant sequence of closed unit discs in the plane, every limit given by the theorem is
  the closed unit disc itself.
* Closed balls of convex bodies in the plane are compact.
-/

namespace MathlibExtTest.Geometry.Convex.BlaschkeSelection

open Set Metric Filter Topology
open MathlibExt.Geometry.Convex.BlaschkeSelection
open scoped Pointwise

/-- The Minkowski-sum infimum for the points `0` and `1` of the line is their distance `1`. -/
example : sInf {ε : ℝ | 0 ≤ ε ∧ ({0} : Set ℝ) ⊆ {1} + ε • closedBall (0 : ℝ) 1 ∧
    ({1} : Set ℝ) ⊆ {0} + ε • closedBall (0 : ℝ) 1} = 1 := by
  rw [← hausdorffDist_eq_sInf isCompact_singleton isCompact_singleton (singleton_nonempty _)
    (singleton_nonempty _), hausdorffDist_singleton, Real.dist_eq]
  norm_num

/-- The theorem's limit for a constant sequence of closed unit discs is that disc. -/
example : ∀ L : Set (EuclideanSpace ℝ (Fin 2)), IsCompact L → Convex ℝ L → L.Nonempty →
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun _ : ℕ =>
      hausdorffDist (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) L) atTop (𝓝 0)) →
    L = closedBall 0 1 := by
  intro L hLc _ hLne ⟨_, _, hlim⟩
  have h0 : hausdorffDist (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) L = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  exact ((isClosed_closedBall.hausdorffDist_zero_iff_eq hLc.isClosed
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_closedBall.2 zero_le_one) hLne
      isBounded_closedBall hLc.isBounded)).1 h0).symm

/-- The theorem applies to the constant sequence of closed unit discs, in the ball of radius `1`. -/
example : ∃ L : Set (EuclideanSpace ℝ (Fin 2)), IsCompact L ∧ Convex ℝ L ∧ L.Nonempty ∧
    L ⊆ closedBall 0 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun _ : ℕ => hausdorffDist (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) L) atTop
        (𝓝 0) :=
  blaschke_selection 2 (by norm_num) one_pos (fun _ => closedBall 0 1)
    (fun _ => isCompact_closedBall 0 1) (fun _ => convex_closedBall 0 1)
    (fun _ => nonempty_closedBall.2 zero_le_one) (fun _ => subset_rfl)

/-- Closed balls of convex bodies in the plane are compact. -/
example (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : IsCompact (closedBall K r) :=
  isCompact_of_isClosed_of_isBounded 2 (by norm_num) isClosed_closedBall isBounded_closedBall

/-- The convex bodies of the plane form a proper metric space. -/
example : ProperSpace (ConvexBody (EuclideanSpace ℝ (Fin 2))) := inferInstance

end MathlibExtTest.Geometry.Convex.BlaschkeSelection
