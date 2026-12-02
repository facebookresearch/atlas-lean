/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.Lorentzian

/-!
# Tests for Lorentzian space
-/

open MathlibExt.Hyperbolic Real

-- The time axis vector `(1, 0)` has Lorentz square `-1` and is future-pointing time-like.
example (n : ℕ) : lorentzForm ((1, 0) : Minkowski n) (1, 0) = -1 := by simp [lorentzForm_apply]

example (n : ℕ) : IsFutureTimelike ((1, 0) : Minkowski n) := by
  rw [isFutureTimelike_iff]
  simp

-- A purely spatial unit vector is space-like and Lorentz orthogonal to the time axis.
example (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    IsSpacelike ((0, v) : Minkowski n) ∧ lorentzForm ((1, 0) : Minkowski n) (0, v) = 0 := by
  refine ⟨?_, by simp [lorentzForm_apply]⟩
  rw [IsSpacelike, lorentzForm_self, hv]
  norm_num

-- A light-like vector: time coordinate equal to the norm of the space part.
example (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : IsLightlike ((‖v‖, v) : Minkowski n) := by
  rw [IsLightlike, lorentzForm_self]
  simp

-- Sums and positive multiples of future-pointing vectors are future-pointing.
example {n : ℕ} {x y : Minkowski n} (hx : IsFutureTimelike x) (hy : IsFutureTimelike y) :
    IsFutureTimelike ((2 : ℝ) • x + y) :=
  (hx.smul two_pos).add hy

-- Reverse Cauchy–Schwarz against the time axis: `lorentzForm (1, 0) x = -x.1 ≤ -timeNorm x`,
-- i.e. the time coordinate of a future-pointing vector is at least its time-norm.
example {n : ℕ} {x : Minkowski n} (hx : IsFutureTimelike x) : timeNorm x ≤ x.1 := by
  have h1 : IsFutureTimelike ((1, 0) : Minkowski n) := by
    rw [isFutureTimelike_iff]; simp
  have h := h1.lorentzForm_le hx
  have ht : timeNorm ((1, 0) : Minkowski n) = 1 := by simp [timeNorm, lorentzForm_apply]
  simp only [ht, lorentzForm_apply, inner_zero_left, one_mul, zero_sub] at h
  linarith

-- The time-like angle between the time axis and a boosted vector `(cosh t, sinh t • v)`.
example (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) (t : ℝ) :
    timeAngle ((1, 0) : Minkowski n) (cosh t, sinh t • v) = |t| := by
  have hself : lorentzForm ((cosh t, sinh t • v) : Minkowski n) (cosh t, sinh t • v) = -1 := by
    rw [lorentzForm_self, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
    linarith [cosh_sq_sub_sinh_sq t]
  have h1 : timeNorm ((1, 0) : Minkowski n) = 1 := by simp [timeNorm, lorentzForm_apply]
  have h2 : timeNorm ((cosh t, sinh t • v) : Minkowski n) = 1 := by
    rw [timeNorm, hself, neg_neg, sqrt_one]
  rw [timeAngle, h1, h2, lorentzForm_apply]
  simp only [inner_zero_left, one_mul, zero_sub, neg_neg, mul_one, div_one]
  rw [← cosh_abs, arcosh_cosh (abs_nonneg t)]

-- Negation preserves the Lorentz form, as polarisation confirms from Lorentz squares.
example (n : ℕ) (x y : Minkowski n) :
    lorentzForm ((-LinearMap.id : Minkowski n →ₗ[ℝ] Minkowski n) x)
      ((-LinearMap.id : Minkowski n →ₗ[ℝ] Minkowski n) y) = lorentzForm x y :=
  (lorentzForm_map_iff _).mpr (fun z => by simp [lorentzForm_apply]; ring) x y

-- Reverse Cauchy–Schwarz is strict for non-proportional future vectors.
example {n : ℕ} {x y : Minkowski n} (hx : IsFutureTimelike x) (hy : IsFutureTimelike y)
    (hxy : ∀ t : ℝ, y ≠ t • x) : lorentzForm x y < -timeNorm x * timeNorm y :=
  lt_of_le_of_ne (hx.lorentzForm_le hy) fun h => by
    obtain ⟨t, ht⟩ := (hx.lorentzForm_eq_iff hy).mp h
    exact hxy t ht

-- The mixed-sheet reverse Cauchy–Schwarz inequality: a future and a past time-like vector.
example {n : ℕ} {x y : Minkowski n} (hx : IsFutureTimelike x) (hy : IsPastTimelike y) :
    timeNorm x * timeNorm y ≤ |lorentzForm x y| :=
  hx.1.timeNorm_mul_timeNorm_le_abs hy.1
