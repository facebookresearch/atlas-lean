/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.CompactQuadratics

/-! # Boundary and sharpness tests for bounded quadratic functions -/

open Real Set

namespace CompactQuadraticsTest

-- No affine terms can compensate for an oversized quadratic coefficient.
example (a b : ℝ) : ¬ ∀ x ∈ Icc (0 : ℝ) 1, |a + b * x + 9 * x ^ 2| ≤ 1 := by
  intro h
  have hc := (abs_coeff_le_of_quadratic_bounded h).2.2
  norm_num at hc

-- A universal improvement of the linear coefficient fails already at seven.
example : ¬ ∀ a b c : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, |a + b * x + c * x ^ 2| ≤ 1) → |b| ≤ 7 := by
  obtain ⟨a, b, c, h, _, hb, _⟩ := exists_quadratic_attaining_coeff_bounds
  intro hu
  linarith [hu a b c h]

private abbrev U := Icc (0 : ℝ) 1

private def family : Set C(U, ℝ) := {f | (∃ a b c : ℝ,
  ∀ x, f x = a + b * (x : ℝ) + c * (x : ℝ) ^ 2) ∧ ∀ x, |f x| ≤ 1}

-- Lower-degree members are included, while constants outside the unit ball are not.
example : IsClosed family ∧ ContinuousMap.const U (-1 : ℝ) ∈ family ∧
    ContinuousMap.const U (2 : ℝ) ∉ family := by
  refine ⟨isCompact_bounded_quadratics_unitInterval.isClosed, ?_, ?_⟩
  · refine ⟨⟨-1, 0, 0, fun x ↦ by simp⟩, fun x ↦ by norm_num⟩
  · intro h
    have hh := h.2 (⟨0, by norm_num⟩ : U)
    norm_num at hh

end CompactQuadraticsTest
