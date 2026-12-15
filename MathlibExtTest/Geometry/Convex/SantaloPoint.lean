/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.Covering
import MathlibExt.Geometry.Convex.SantaloPoint

open MeasureTheory Metric Set
open scoped Pointwise
open MetaMathlibExt (polarSet polarSet_closedUnitBall)
open MathlibExt.Geometry.Convex MathlibExt.MeasureTheory

namespace MathlibExtTest.Geometry.Convex.SantaloPoint

/-! The closed unit ball of the Euclidean plane is a convex body with Santaló point the origin. -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private theorem ball_nonempty : (closedBall (0 : E2) 1).Nonempty := ⟨0, by simp⟩

private theorem ball_interior : (interior (closedBall (0 : E2) 1)).Nonempty :=
  ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩

private theorem ball_symm : -closedBall (0 : E2) 1 = closedBall 0 1 := by
  ext x; simp

-- The support function of the closed unit ball is the norm.
private theorem supportFunction_ball (y : E2) :
    supportFunction (closedBall (0 : E2) 1) y = ‖y‖ := by
  apply le_antisymm
  · simpa using supportFunction_le_mul_norm ball_nonempty (R := 1) subset_rfl y
  · by_cases hy : y = 0
    · subst hy
      simp [supportFunction_zero (isCompact_closedBall (0 : E2) 1) ball_nonempty]
    · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmem : ‖y‖⁻¹ • y ∈ closedBall (0 : E2) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have := inner_le_supportFunction (isCompact_closedBall (0 : E2) 1) hmem y
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at this
      have e : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp
      simpa [e] using this

-- The polar of the ball, seen through the support function.
example (y : E2) :
    y ∈ polarSet ((fun x => x - 0) '' closedBall (0 : E2) 1) ↔ ‖y‖ ≤ 1 := by
  rw [mem_polarSet_translate_iff (isCompact_closedBall (0 : E2) 1) ball_nonempty,
    supportFunction_ball]
  simp

-- At the center, `Φ_K` is the volume of the unit ball, as the unit ball is self-polar.
example : santaloFunction (closedBall (0 : E2) 1) 0 = volume.real (closedBall (0 : E2) 1) := by
  unfold santaloFunction
  simp [polarSet_closedUnitBall]

-- `Φ_K` is positive at the center, as the polar there has positive volume.
example : 0 < santaloFunction (closedBall (0 : E2) 1) 0 := by
  have : santaloFunction (closedBall (0 : E2) 1) 0 = volume.real (closedBall (0 : E2) 1) := by
    unfold santaloFunction
    simp [polarSet_closedUnitBall]
  rw [this]
  exact ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne

-- The origin is the Santaló point of the closed unit ball.
private theorem isSantaloPoint_ball : IsSantaloPoint (closedBall (0 : E2) 1) 0 :=
  isSantaloPoint_zero_of_neg_eq (isCompact_closedBall _ _) (convex_closedBall _ _) ball_interior
    ball_symm

-- Existence and uniqueness for the ball.
example : ∃! s, IsSantaloPoint (closedBall (0 : E2) 1) s :=
  existsUnique_isSantaloPoint (isCompact_closedBall _ _) (convex_closedBall _ _) ball_interior

-- The theorem applies to the convex bodies of `ℝⁿ` (compact convex sets with nonempty interior)
-- of the existing development, in every dimension, `n ≥ 1` included.
example (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : ConvexCovering.IsConvexBody K) : ∃! s, IsSantaloPoint K s :=
  existsUnique_isSantaloPoint hK.1 hK.2.1 hK.2.2

-- A negative test: no other point of the plane is a Santaló point of the ball.
example (z : E2) (hz : z ≠ 0) : ¬ IsSantaloPoint (closedBall (0 : E2) 1) z := fun h =>
  hz (h.unique (isCompact_closedBall _ _) (convex_closedBall _ _) isSantaloPoint_ball)

-- A negative test: a boundary point is never a Santaló point, as it is not interior.
example (z : E2) (hz : ‖z‖ = 1) : ¬ IsSantaloPoint (closedBall (0 : E2) 1) z := by
  intro h
  have := h.1
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
  linarith

-- The exponential integral of the norm: `∫ exp (-‖y‖) = 2! * vol (closed unit ball)` in the plane.
-- The hypotheses of the identity hold for the norm.
example : ∫⁻ y : E2, ENNReal.ofReal (Real.exp (-‖y‖)) = 2 * volume (closedBall (0 : E2) 1) := by
  have h := lintegral_exp_neg_of_homogeneous (volume : Measure E2) (g := fun y : E2 => ‖y‖)
    measurable_norm (fun _ => norm_nonneg _) (fun t ht y => by
      simp [norm_smul, abs_of_pos ht])
  have hset : {y : E2 | ‖y‖ ≤ 1} = closedBall 0 1 := by ext y; simp
  simpa [hset, finrank_euclideanSpace] using h

end MathlibExtTest.Geometry.Convex.SantaloPoint
