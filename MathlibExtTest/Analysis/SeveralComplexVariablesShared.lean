/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SeveralComplexVariablesShared

/-! # Fatou-Bieberbach domains, pseudoconvex domains and bounded-iterate Fatou sets -/

namespace MathlibExtTest.SeveralComplexVariablesShared

open MathlibExt.Analysis.SeveralComplexVariablesShared

/-- A Fatou-Bieberbach domain is a proper subset. -/
example (n : ℕ) (Ω : Set (Fin n → ℂ)) (h : IsFatouBieberbachDomain n Ω) : Ω ≠ Set.univ :=
  h.2.2.2.1

/-- A pseudoconvex domain is open. -/
example (n : ℕ) (Ω : Set (Fin n → ℂ)) (h : IsPseudoconvexDomain n Ω) : IsOpen Ω :=
  h.2.1

/-- Every point lies in the bounded-iterate Fatou set of the identity map. -/
example (z : Fin 2 → ℂ) : z ∈ fatouSet id := by
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ‖z‖ + 1, fun k w hw => ?_⟩
  rw [Function.iterate_id, id]
  have h1 := norm_sub_norm_le w z
  have h2 := mem_ball_iff_norm.mp hw
  linarith

end MathlibExtTest.SeveralComplexVariablesShared
