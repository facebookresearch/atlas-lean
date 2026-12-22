/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThePadicLambertInverseAndItsExactContractionErrors

open MetaMathlibExt NormedSpace

example : ∃ w : ℚ_[3], w * exp w = 3 ∧ ‖w - 27723‖ ≤ (1 / 3 : ℝ) ^ 10 := by
  obtain ⟨w, _, h, d⟩ := ternary_lambert_inverse_at_three
  exact ⟨w, h, d⟩
