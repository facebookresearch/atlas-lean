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

/-!
# Distance from a symmetric parallax baseline

Two observers at `A` and `B` see a point source `S` with `dist S A = dist S B`. The source then
lies on the perpendicular bisector of the baseline: the midpoint `M` of `A` and `B` is the foot of
the perpendicular from `S`, so `S`, `M` and `A` form a right triangle with legs `b`, half the
baseline, and `d = dist S M`. Computing the cosine of the angle at `S` between the two lines of
sight gives `∠ A S B = 2 * arctan (b / d)`.

## Main results

* `WantedExt.Physics.parallax_angle_eq_two_mul_arctan`: `∠ A S B = 2 * arctan (b / d)` in any
  Euclidean affine space.
* `WantedExt.Physics.parallax_distance`: in `EuclideanSpace ℝ (Fin 3)`, the parallax angle
  `p = ∠ A S B / 2` satisfies `0 < p < π / 2`, `p = arctan (b / d)` and `d = b / tan p`.
-/

namespace WantedExt.Physics

open Real EuclideanGeometry

/-- In a Euclidean affine space, let `A` and `B` be points with `dist A B = 2 * b`, and let `S` be
a point with `dist S A = dist S B` at distance `d > 0` from the midpoint `midpoint ℝ A B`. Then the
angle at `S` between the lines of sight to `A` and to `B` is `∠ A S B = 2 * arctan (b / d)`. -/
public theorem parallax_angle_eq_two_mul_arctan {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {b d : ℝ} (hd : 0 < d)
    {A B S : P} (hAB : dist A B = 2 * b) (hS : dist S A = dist S B)
    (hSM : dist S (midpoint ℝ A B) = d) :
    ∠ A S B = 2 * arctan (b / d) := by
  have hb : 0 ≤ b := by
    have := dist_nonneg (x := A) (y := B)
    linarith
  set M := midpoint ℝ A B with hM
  set u : V := A -ᵥ M with hu
  set w : V := S -ᵥ M with hw
  have huB : B -ᵥ M = -u := by
    rw [hu, hM, left_vsub_midpoint, right_vsub_midpoint, ← smul_neg, neg_vsub_eq_vsub_rev]
  have hnu : ‖u‖ = b := by
    rw [hu, hM, left_vsub_midpoint, norm_smul, ← dist_eq_norm_vsub V, hAB, invOf_eq_inv]
    norm_num
    ring
  have hnw : ‖w‖ = d := by
    rw [hw, ← dist_eq_norm_vsub V, hSM]
  have hAS : A -ᵥ S = u - w := by
    rw [hu, hw, vsub_sub_vsub_cancel_right]
  have hBS : B -ᵥ S = -u - w := by
    rw [← huB, hw, vsub_sub_vsub_cancel_right]
  have hperp : inner ℝ u w = 0 := by
    have h₁ : dist S A ^ 2 = dist S B ^ 2 := by rw [hS]
    rw [dist_comm S A, dist_comm S B, dist_eq_norm_vsub V, dist_eq_norm_vsub V, hAS, hBS,
      norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left] at h₁
    linarith
  have hA : ‖u - w‖ ^ 2 = b ^ 2 + d ^ 2 := by
    rw [norm_sub_sq_real, hperp, hnu, hnw]
    ring
  have hB : ‖-u - w‖ ^ 2 = b ^ 2 + d ^ 2 := by
    rw [norm_sub_sq_real, norm_neg, inner_neg_left, hperp, hnu, hnw]
    ring
  have hinner : inner ℝ (u - w) (-u - w) = d ^ 2 - b ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnu, hnw]
    linarith [real_inner_comm u w]
  have hprod : ‖u - w‖ * ‖-u - w‖ = b ^ 2 + d ^ 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (u - w)), ← Real.sqrt_sq (norm_nonneg (-u - w)), hA, hB,
      Real.mul_self_sqrt (by positivity)]
  have hθ₀ : 0 ≤ 2 * arctan (b / d) := by
    have := arctan_nonneg.2 (div_nonneg hb hd.le)
    linarith
  have hθπ : 2 * arctan (b / d) ≤ π := by
    have := arctan_lt_pi_div_two (b / d)
    linarith
  have hcos : cos (2 * arctan (b / d)) = (d ^ 2 - b ^ 2) / (b ^ 2 + d ^ 2) := by
    rw [cos_two_mul, cos_arctan, div_pow, one_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [hAS, hBS, hinner, hprod, ← hcos, arccos_cos hθ₀ hθπ]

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
  intro p
  have hp : p = arctan (b / d) := by
    change ∠ A S B / 2 = _
    rw [parallax_angle_eq_two_mul_arctan hd hAB hS hSM]
    ring
  refine ⟨?_, ?_, hp, ?_⟩
  · rw [hp]
    exact arctan_pos.2 (div_pos hb hd)
  · rw [hp]
    exact arctan_lt_pi_div_two _
  · rw [hp, tan_arctan]
    field_simp

end WantedExt.Physics
