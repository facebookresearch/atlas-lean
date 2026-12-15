/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ClippedFiniteKernel
import Mathlib.Tactic.NormNum

open Filter Topology BigOperators

private inductive Site
  | output
  | left
  | right
  deriving DecidableEq

private def inputs : Site → Finset Site
  | .output => {.left, .right}
  | _ => ∅

private noncomputable def ceiling : Site → ℝ
  | .output => 3
  | _ => 1

private noncomputable def weights (_ _ : Site) : ℝ := 1

private theorem weights_nonneg (i j : Site) (_hj : j ∈ inputs i) : 0 ≤ weights i j :=
  zero_le_one

private theorem ceiling_nonneg (i : Site) : 0 ≤ ceiling i := by
  cases i <;> norm_num [ceiling]

private theorem left_not_right : Site.left ∉ ({Site.right} : Finset Site) := by simp

-- Both inputs have positive initial values and contribute to the first update.
example : clippedKernelEnvelope inputs weights ceiling 1 .output = 2 := by
  norm_num [inputs, weights, ceiling, Finset.sum_insert left_not_right, min_def]

private theorem output_two_steps (d : ℕ) :
    clippedKernelEnvelope inputs weights ceiling (d + 1 + 1) .output = 0 := by
  have left : clippedKernelEnvelope inputs weights ceiling (d + 1) .left = 0 := by
    norm_num [inputs, ceiling, min_def]
  have right : clippedKernelEnvelope inputs weights ceiling (d + 1) .right = 0 := by
    norm_num [inputs, ceiling, min_def]
  rw [clippedKernelEnvelope_succ]
  norm_num [inputs, weights, ceiling, Finset.sum_insert left_not_right, left, right, min_def]

-- The row sum at the output is two; decay still holds for arbitrary vanishing errors.
example (x e : ℕ → Site → ℝ) (bounded : ∀ k i, |x k i| ≤ ceiling i)
    (step : ∀ k i, |x (k + 1) i| ≤ (∑ j ∈ inputs i, |x k j|) + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ x k .output) atTop (𝓝 0) := by
  have decay : Tendsto (fun d ↦ clippedKernelEnvelope inputs weights ceiling d .output)
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    refine ⟨2, fun k hk ↦ ?_⟩
    have h : k - 2 + 1 + 1 = k := by omega
    have zero := output_two_steps (k - 2)
    rw [h] at zero
    simpa only [zero, dist_self] using hε
  exact (clipped_finite_kernel_decay_iff inputs weights ceiling weights_nonneg
    ceiling_nonneg .output).mp decay x e bounded
      (fun k i ↦ by simpa only [weights, one_mul] using step k i) vanish
