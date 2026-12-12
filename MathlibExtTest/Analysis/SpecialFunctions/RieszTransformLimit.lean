/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.RieszTransformLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

-- Bass's `j`-th coordinate kernel `y_j / |y|^{n+1}` on `ℝ³`.
example {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ ↦ ∫ y in {y : EuclideanSpace ℝ (Fin 3) | p.1 < ‖y‖ ∧ ‖y‖ < p.2},
      f (x - y) * (y j / ‖y‖ ^ 4)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  obtain ⟨L, hL⟩ := RieszTransformLimit.exists_tendsto_integral_riesz (μ := volume) hf hsupp
    (EuclideanSpace.single j 1) x
  refine ⟨L, hL.congr fun p ↦ ?_⟩
  congr 1; ext y
  simp [EuclideanSpace.inner_single_left, finrank_euclideanSpace]

-- On `ℝ` with `v = 1`, the kernel is `y / |y|²`, the kernel of the Hilbert transform.
example {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (x : ℝ) :
    ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ ↦ ∫ y in {y : ℝ | p.1 < ‖y‖ ∧ ‖y‖ < p.2},
      f (x - y) * (y / ‖y‖ ^ 2)) (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  obtain ⟨L, hL⟩ := RieszTransformLimit.exists_tendsto_integral_riesz (μ := volume) hf hsupp 1 x
  refine ⟨L, hL.congr fun p ↦ ?_⟩
  congr 1; ext y
  simp
