/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.HilbertTransformNotIntegrable
import MathlibExt.Analysis.Distribution.CauchyPrincipalValue
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Filter Topology

-- A concrete bump with radii `1` and `2`: its Hilbert transform exists everywhere and is not
-- integrable, with no assumption on the limit.
example : let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    ∃ H : ℝ → ℝ, (∀ x, Tendsto (fun p : ℝ × ℝ ↦
      (1 / Real.pi) * ∫ y in {y : ℝ | p.1 < |y| ∧ |y| < p.2}, φ (x - y) / y)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (H x))) ∧ ¬ Integrable H := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  exact HilbertTransformNotIntegrable.exists_hilbertTransform_not_integrable
    (φ.contDiff (n := 1)) φ.hasCompactSupport (fun _ ↦ φ.nonneg) (fun h ↦ by
      have he := congrFun h 0
      rw [φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le])] at he
      exact one_ne_zero he)

-- The Cauchy principal value of `φ(x)/x` exists for a differentiable integrable `φ`, here a
-- smooth bump.
open MathlibExt.Analysis.Distribution.CauchyPrincipalValueWanted in
example (φ : ContDiffBump (0 : ℝ)) : ∃ L : ℝ, Tendsto
    (fun ε : ℝ ↦ ∫ x in {x : ℝ | ε ≤ |x|}, φ x / x) (𝓝[>] 0) (𝓝 L) :=
  cauchyPrincipalValue_exists_of_differentiable ((φ.contDiff (n := 1)).differentiable one_ne_zero)
    φ.integrable
