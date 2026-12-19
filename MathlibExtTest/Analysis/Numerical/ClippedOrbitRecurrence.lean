/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ClippedOrbitRecurrence
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum

open Filter Topology Function

private noncomputable def ceiling : Bool → ℝ
  | false => 1
  | true => 0

private theorem ceiling_nonneg (i : Bool) : 0 ≤ ceiling i := by
  cases i <;> norm_num [ceiling]

private theorem clipped_true (d : ℕ) :
    clippedOrbitEnvelope Bool.not (fun _ ↦ 1) ceiling d true = 0 := by
  have h := clippedOrbitEnvelope_bounds Bool.not (fun _ ↦ 1) ceiling (fun _ ↦ zero_le_one)
    ceiling_nonneg d true
  exact le_antisymm h.2 h.1

private theorem clipped_succ_zero (d : ℕ) (i : Bool) :
    clippedOrbitEnvelope Bool.not (fun _ ↦ 1) ceiling (d + 1) i = 0 := by
  cases i
  · rw [clippedOrbitEnvelope_succ]
    change min (ceiling false) (1 * clippedOrbitEnvelope Bool.not (fun _ ↦ 1) ceiling d true) = 0
    simp [clipped_true, ceiling]
  · exact clipped_true (d + 1)

-- A zero ceiling at one coordinate makes every admissible trajectory decay at the other.
example (x e : ℕ → Bool → ℝ) (bounded : ∀ k i, |x k i| ≤ ceiling i)
    (step : ∀ k i, |x (k + 1) i| ≤ |x k (!i)| + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ x k false) atTop (𝓝 0) := by
  have decay : Tendsto (fun d ↦ clippedOrbitEnvelope Bool.not (fun _ ↦ 1) ceiling d false)
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    refine ⟨1, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa only [clipped_succ_zero, dist_self] using hε
  exact (clipped_orbit_decay_iff Bool.not (fun _ ↦ 1) ceiling (fun _ ↦ zero_le_one)
    ceiling_nonneg false).mp decay x e bounded (fun k i ↦ by simpa only [one_mul] using step k i) vanish

-- For gain one, the unclipped far-end envelope alternates rather than decaying.
example : ¬ Tendsto (fun d ↦ ceiling ((Bool.not^[d]) false)) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
  have first := hN N le_rfl
  have next := hN (N + 1) (Nat.le_succ N)
  rw [Function.iterate_succ_apply'] at next
  cases he : (Bool.not^[N]) false
  · rw [he] at first
    norm_num [ceiling, Real.dist_eq] at first
  · rw [he] at next
    norm_num [ceiling, Real.dist_eq] at next
