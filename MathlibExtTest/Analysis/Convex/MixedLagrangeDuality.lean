/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.MixedLagrangeDuality

open MathlibExt.Analysis.Convex.LagrangeDuality

-- In the problem `min x` subject to `x = 2`, the free multiplier `-1` makes every
-- Lagrangian value exactly `2`, attaining the primal optimum. Clamping equality
-- multipliers to be nonnegative would lose this certificate.
example : mixedDualFunction Set.univ id (fun i : Fin 0 ↦ Fin.elim0 i)
    (fun x (_ : Fin 1) ↦ x - 2) 0 (fun _ ↦ -1) = (2 : EReal) := by
  norm_num [mixedDualFunction, dualFunction, lagrangian]
  rfl

-- No equality equations recovers the original inequality-only dual function.
example {E ι : Type*} [Fintype ι] (D : Set E) (f₀ : E → ℝ) (f : ι → E → ℝ) (μ : ι → ℝ) :
    mixedDualFunction D f₀ f (fun _ (_ : Fin 0) ↦ 0) μ 0 = dualFunction D f₀ f μ := by
  simp [mixedDualFunction]
