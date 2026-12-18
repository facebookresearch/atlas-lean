/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.DopplerBroadenedLine

/-! # Tests for the Doppler-broadened line profile -/

open MeasureTheory ProbabilityTheory Real Set Domains.Physics WantedExt.Physics

-- The Doppler-shifted frequency has mean `ν₀` and variance `(ν₀ / c) ^ 2 * (k * T / M)`.
example {k T M ν₀ c : ℝ} (hk : 0 < k) (hT : 0 < T) (hM : 0 < M) (hν₀ : 0 < ν₀) (hc : 0 < c)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → ℝ)
    (hV : HasLaw V (gaussianReal 0 (k * T / M).toNNReal) P) :
    P[fun ω => ν₀ * (1 + V ω / c)] = ν₀ ∧
      Var[fun ω => ν₀ * (1 + V ω / c); P] = (ν₀ / c) ^ 2 * (k * T / M) := by
  have hlaw := (doppler_broadened_line hk hT hM hν₀ hc P V hV).1
  refine ⟨by rw [hlaw.integral_eq, integral_id_gaussianReal], ?_⟩
  rw [hlaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity), mul_pow,
    sq_sqrt (by positivity)]

-- With `k = T = ν₀ = c = 1` and `M = 8 * log 2`, the identity of `ℝ` under the velocity law
-- satisfies the hypotheses, the full width at half maximum is `1`, and the profile is at least
-- half of its maximum exactly on `[1 / 2, 3 / 2]`.
example : {x : ℝ | (1 / 2) * gaussianPDFReal 1 (1 / (8 * log 2)).toNNReal 1 ≤
    gaussianPDFReal 1 (1 / (8 * log 2)).toNNReal x} = Icc (1 / 2) (3 / 2) := by
  have hM : (0 : ℝ) < 8 * log 2 := by positivity
  obtain ⟨-, hband, -⟩ := doppler_broadened_line one_pos one_pos hM one_pos one_pos
    (gaussianReal 0 (1 * 1 / (8 * log 2)).toNNReal) id HasLaw.id
  have hσ : ((1 : ℝ) / 1 * √(1 * 1 / (8 * log 2))) ^ 2 = 1 / (8 * log 2) := by
    rw [div_one, one_mul, one_mul, sq_sqrt (by positivity)]
  have hwidth : (1 : ℝ) / 1 * √(8 * 1 * 1 * log 2 / (8 * log 2)) = 1 := by
    rw [mul_one, mul_one, div_self hM.ne', sqrt_one, div_one, one_mul]
  rw [hσ, hwidth] at hband
  rw [hband]
  norm_num

-- With velocity variance `0` (zero temperature, which the main theorem excludes) the line is not
-- broadened: the frequency has the Dirac law at `ν₀`, for every real `ν₀` and `c`.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → ℝ} (ν₀ c : ℝ)
    (hV : HasLaw V (Measure.dirac 0) P) :
    HasLaw (fun ω => ν₀ * (1 + V ω / c)) (Measure.dirac ν₀) P := by
  have h := hasLaw_doppler_shift (s := 0) (by rwa [gaussianReal_zero_var]) ν₀ c
  rwa [mul_zero, gaussianReal_zero_var] at h

-- For `c = 0`, with `x / 0 = 0`, the frequency has the Dirac law at `ν₀`, whatever the variance
-- of the centred normal law of the velocity component.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → ℝ} {s : NNReal} (ν₀ : ℝ)
    (hV : HasLaw V (gaussianReal 0 s) P) :
    HasLaw (fun ω => ν₀ * (1 + V ω / 0)) (Measure.dirac ν₀) P := by
  have h := hasLaw_doppler_shift hV ν₀ 0
  rwa [div_zero, show (NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg _)) = 0 by ext; simp, zero_mul,
    gaussianReal_zero_var] at h
