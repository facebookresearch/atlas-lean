/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.HausdorffEuclidean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for Hausdorff measure on Euclidean space
-/

open MeasureTheory Measure Metric Real
open scoped ENNReal Manifold

-- In the plane, the raw two-dimensional Hausdorff measure is `4 / π` times area. (The dimension
-- is written as a natural number, cast to `ℝ`, as in the statements.)
example : (μH[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) = (4 / ENNReal.ofReal π) • volume := by
  rw [MathlibExt.EuclideanSpace.hausdorffMeasure_eq_smul_volume, EuclideanSpace.volume_ball_fin_two]
  norm_num

-- The same constant on the complex plane, through the inner product space form.
example : (μH[(2 : ℕ)] : Measure ℂ) = (4 / ENNReal.ofReal π) • volume := by
  have h := MathlibExt.InnerProductSpace.hausdorffMeasure_eq_smul_volume (V := ℂ)
  rw [Complex.finrank_real_complex, EuclideanSpace.volume_ball_fin_two] at h
  rw [h]
  norm_num

-- A ball of radius `r` in three-space has raw Hausdorff measure `(2r)³`.
example (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    μH[(3 : ℕ)] (ball x r) = ENNReal.ofReal (8 * r ^ 3) := by
  rw [MathlibExt.EuclideanSpace.hausdorffMeasure_ball x hr, ← ENNReal.ofReal_pow (by positivity)]
  ring_nf

-- Mathlib's Euclidean Hausdorff measure is `π / 4` times the raw one in dimension two.
example {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (μHE[2] : Measure X) = (ENNReal.ofReal π / 4) • μH[(2 : ℕ)] := by
  rw [MathlibExt.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure,
    EuclideanSpace.volume_ball_fin_two]
  norm_num

-- The normalised Hausdorff measure and Mathlib's Euclidean Hausdorff measure agree.
example {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    Manifold.normalizedHausdorffMeasure n X = μHE[n] :=
  Manifold.normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure n X

-- The Riemannian volume of the real line and of the complex plane is Lebesgue measure.
example : Manifold.riemannianVolume 𝓘(ℝ, ℝ) ℝ = volume :=
  Manifold.riemannianVolume_innerProductSpace ℝ

example : Manifold.riemannianVolume 𝓘(ℝ, ℂ) ℂ = volume :=
  Manifold.riemannianVolume_innerProductSpace ℂ

example (n : ℕ) :
    Manifold.normalizedHausdorffMeasure n (EuclideanSpace ℝ (Fin n)) = volume :=
  Manifold.normalizedHausdorffMeasure_euclideanSpace n

-- In dimension `0`, `μH[0]` is counting measure and the one-point space has measure `1 = 2 ^ 0`.
example : μH[(0 : ℕ)] (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have h := MathlibExt.EuclideanSpace.hausdorffMeasure_ball_zero_one 0
  have hball : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
    ext p
    simp [Subsingleton.elim p 0]
  rwa [hball, pow_zero] at h
