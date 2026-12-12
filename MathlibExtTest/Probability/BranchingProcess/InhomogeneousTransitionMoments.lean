/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.InhomogeneousTransitionMoments

open Real MeasureTheory Set
open MathlibExt.Probability.InhomogeneousLinearBirthDeath

-- No elapsed time: a nonzero initial population cannot already be extinct.
example (b d : ℝ → ℝ) (y : ℕ) : transitionProb b d 0 0 (y + 1) 0 = 0 := by
  rw [transitionProb_extinction (by simp) (by simp) (by simp [birthIntegral])]
  simp [rho, birthIntegral]

-- The dichotomy supplies an actual limit in [0,1], without imposing limits on the rates.
example {b d : ℝ → ℝ} {s : ℝ} (hb : ∀ t, s ≤ t → IntervalIntegrable b volume s t)
    (hd : ∀ t, s ≤ t → IntervalIntegrable d volume s t)
    (hb0 : ∀ t, s ≤ t → 0 ≤ b t) (hd0 : ∀ t, s ≤ t → 0 ≤ d t) (y : ℕ) :
    ∃ p ∈ Icc (0 : ℝ) 1,
      Filter.Tendsto (fun t ↦ transitionProb b d s t y 0) Filter.atTop (nhds p) := by
  rcases (ultimate_extinction_dichotomy hb hd hb0 hd0 y).2.2 with ⟨L, hL, _, h⟩ | ⟨_, h⟩
  · have hpos : 0 < L := by linarith
    have h0 : 0 ≤ 1 - 1 / L := sub_nonneg.mpr ((div_le_one hpos).mpr hL)
    refine ⟨_, ⟨pow_nonneg h0 y, pow_le_one₀ h0 (by linarith [one_div_pos.mpr hpos])⟩, h⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h⟩

-- Critical unit rates give ψ=1, φ=t and variance 2yt, rather than zero.
example (y : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) - y) ^ 2 * transitionProb (fun _ ↦ 1) (fun _ ↦ 1) 0 t y n)
      (2 * y * t) := by
  have hφ : birthIntegral (fun _ ↦ 1) (fun _ ↦ 1) 0 t = t := by simp [birthIntegral, rho]
  have h := hasSum_transitionProb_variance (b := fun _ ↦ 1) (d := fun _ ↦ 1)
    (s := 0) (t := t) intervalIntegrable_const intervalIntegrable_const (by rwa [hφ]) y
  simpa [hφ, rho, mul_comm, mul_left_comm, mul_assoc] using h
