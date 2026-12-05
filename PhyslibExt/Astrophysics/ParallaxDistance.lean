/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Distance from a symmetric parallax baseline

## i. Overview

The two right triangles at the baseline midpoint give the exact distance from the half-angle.

## iv. References

- Michael Richmond, [*Heliocentric parallax*][richmond], for the exact tangent rule.
- [*Astronomy 2e*, §19.2][openstax], for the geometry and the astronomical half-angle convention.

[richmond]: http://spiff.rit.edu/classes/phys440/lectures/helio_para/helio_para.html
[openstax]: https://openstax.org/books/astronomy-2e/pages/19-2-surveying-the-stars
-/

namespace WantedExt.Physics

open Real EuclideanGeometry

/-- Two observers at `A` and `B` in Euclidean space, with baseline length `dist A B = 2 * b`,
`b > 0`, see the same stationary point source `S` in the perpendicular-bisector geometry:
`dist S A = dist S B`, at distance `d > 0` from the midpoint `midpoint ℝ A B` of the baseline. The
parallax angle `p` is half the angle between the two lines of sight, `p = ∠ A S B / 2`, in
radians. Then `0 < p < π / 2`, `p = arctan (b / d)` and `d = b / tan p`. The full angular
displacement is `∠ A S B = 2 * p`, not `p`.

The baseline and the distance are in the same unit: with the baseline in astronomical units the
formula returns a distance in astronomical units. This is a Euclidean model with a stationary
source and a known baseline, not an estimator for noisy fitted parallaxes, and `tan p` is not
replaced by `p`.

Source: Andrew Fraknoi, David Morrison and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022),
§19.2. -/
public theorem parallax_distance {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (A B S : EuclideanSpace ℝ (Fin 3)) (hAB : dist A B = 2 * b) (hS : dist S A = dist S B)
    (hSM : dist S (midpoint ℝ A B) = d) :
    let p : ℝ := ∠ A S B / 2
    0 < p ∧ p < π / 2 ∧ p = arctan (b / d) ∧ d = b / tan p := by
  let M := midpoint ℝ A B
  change dist S M = d at hSM
  have hAB_ne : A ≠ B := by
    intro h
    rw [h, dist_self] at hAB
    linarith
  have hSM_ne : S ≠ M := by
    intro h
    rw [h, dist_self] at hSM
    exact hd.ne' hSM.symm
  have hAM : dist A M = b := by
    change dist A (midpoint ℝ A B) = b
    rw [dist_left_midpoint A B, hAB, ← mul_assoc]
    norm_num [Real.norm_eq_abs]
  have hBM : dist B M = b :=
    (dist_left_midpoint_eq_dist_right_midpoint (𝕜 := ℝ) A B).symm.trans hAM
  have hAMS : ∠ A M S = π / 2 := by
    rw [angle_comm A M S]
    exact angle_left_midpoint_eq_pi_div_two_of_dist_eq hS
  have hBMS : ∠ B M S = π / 2 := by
    rw [angle_comm B M S]
    exact angle_right_midpoint_eq_pi_div_two_of_dist_eq hS
  have hASM : ∠ A S M = arctan (b / d) := by
    rw [angle_comm A S M, angle_eq_arctan_of_angle_eq_pi_div_two hAMS hSM_ne, hAM, hSM]
  have hMSB : ∠ M S B = arctan (b / d) := by
    rw [angle_eq_arctan_of_angle_eq_pi_div_two hBMS hSM_ne, hBM, hSM]
  have hfull : ∠ A S B = 2 * arctan (b / d) := by
    rw [← angle_add_angle_eq_of_sbtw (p := S) (sbtw_midpoint_of_ne ℝ hAB_ne), hASM, hMSB,
      two_mul]
  dsimp
  rw [hfull, mul_comm, mul_div_cancel_right₀ _ two_ne_zero]
  refine ⟨arctan_pos.mpr (div_pos hb hd), arctan_lt_pi_div_two _, rfl, ?_⟩
  rw [tan_arctan]
  field_simp

end WantedExt.Physics
