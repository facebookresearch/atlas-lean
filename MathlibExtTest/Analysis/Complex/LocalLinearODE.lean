/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.LocalLinearODE

/-! # A nonconstant forcing term for the holomorphic linear ODE -/

open Metric
open MathlibExt.Analysis.Complex

-- The construction solves `y' = y + z` with complex time, not merely real time.
example (c : ℂ) : ∃ r > 0, ∃ y : ℂ → ℂ, ∀ z ∈ ball c r, HasDerivAt y (y z + z) z := by
  obtain ⟨r, hr, _, y, hy⟩ := exists_local_linear_ode_solution
    (A := fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (b := id) isOpen_univ
    (differentiableOn_const _) differentiable_id.differentiableOn (Set.mem_univ c)
  exact ⟨r, hr, y, hy⟩
