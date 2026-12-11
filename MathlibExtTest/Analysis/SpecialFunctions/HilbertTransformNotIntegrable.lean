/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.HilbertTransformNotIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Filter Topology

-- A smooth bump centred at `0` has a non-integrable Hilbert transform.
example (φ : ContDiffBump (0 : ℝ)) {H : ℝ → ℝ}
    (hH : ∀ x, Tendsto (fun p : ℝ × ℝ ↦
      (1 / Real.pi) * ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, φ (x - y) / y)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (H x))) :
    ¬ Integrable H :=
  HilbertTransformNotIntegrable.not_integrable_hilbertTransform (φ.contDiff (n := 1))
    φ.hasCompactSupport (fun _ ↦ φ.nonneg) (fun h ↦ by
      have := congrFun h 0
      rw [φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])] at this
      exact one_ne_zero this) hH

-- The same holds for any smooth compactly supported `f ≥ 0` that is somewhere positive.
example {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) (hpos : ∀ x, 0 ≤ f x)
    {x₀ : ℝ} (hx₀ : 0 < f x₀) {H : ℝ → ℝ}
    (hH : ∀ x, Tendsto (fun p : ℝ × ℝ ↦
      (1 / Real.pi) * ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, f (x - y) / y)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (H x))) :
    ¬ Integrable H :=
  HilbertTransformNotIntegrable.not_integrable_hilbertTransform (hf.of_le (by norm_cast)) hsupp
    hpos
    (fun h ↦ by simp [h] at hx₀) hH
