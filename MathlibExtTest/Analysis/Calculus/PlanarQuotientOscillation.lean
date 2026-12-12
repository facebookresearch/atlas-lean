/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.PlanarQuotientOscillation

open ScaleInvariantOscillation Set Metric Filter
open scoped Topology ENNReal

private noncomputable def spike (x : ℝ) : ℝ := if x = 0 then 1 else 0

private lemma spike_scale (r : ℝ) (hr : 0 < r) (x : ℝ) : spike (r • x) = spike x := by
  simp [spike, smul_eq_mul, hr.ne']

private lemma spike_range : range spike = ({0, 1} : Set ℝ) := by
  ext y; constructor
  · rintro ⟨x, rfl⟩; by_cases hx : x = 0 <;> simp [spike, hx]
  · rintro (rfl | hy)
    · exact ⟨1, by norm_num [spike]⟩
    · exact ⟨0, by simpa [spike] using hy.symm⟩

-- Even a very small neighbourhood contains both the origin's value and a nonzero input's value.
example : spike '' ball (0 : ℝ) (1 / 100) = ({0, 1} : Set ℝ) := by
  rw [image_nhds_eq_range spike_scale (ball_mem_nhds _ (by norm_num)), spike_range]

-- Including the origin matters: this scale-invariant function is constant on the punctured line.
example : oscillation spike 0 = 1 := by
  rw [oscillation_zero_eq_ediam_range spike_scale, spike_range, ediam_pair, edist_dist]
  norm_num [Real.dist_eq]

private noncomputable abbrev f (p : ℝ × ℝ) := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

-- Test both endpoints and a value strictly between them, all in a prescribed tiny ball.
example : ∀ y ∈ ({-(1 / 2), (1 / 4), (1 / 2)} : Set ℝ), ∃ p ∈ ball (0 : ℝ × ℝ) (1 / 100),
    f p = y := by
  intro y hy
  have h := image_planar_quotient (ball_mem_nhds (0 : ℝ × ℝ) (by norm_num : 0 < (1 : ℝ) / 100))
  have hm : y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num
  change y ∈ f '' ball (0 : ℝ × ℝ) (1 / 100)
  rw [show f '' ball (0 : ℝ × ℝ) (1 / 100) = Icc (-(1 / 2)) (1 / 2) from h]
  exact hm

example : oscillation f 0 = 1 ∧ oscillation f (0, 1) = 0 := by
  exact ⟨by simpa using oscillation_planar_quotient 0,
    by simpa using oscillation_planar_quotient ((0, 1) : ℝ × ℝ)⟩
