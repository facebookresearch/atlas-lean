/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenZetaTranscendence

/-! # The first even zeta value is not rational -/

example (q : ℚ) : (∑' n : ℕ, 1 / (n : ℝ) ^ 2) ≠ (q : ℝ) := by
  intro h
  have ht := Real.transcendental_zeta_even (m := 1) (by decide)
  rw [show 2 * (1 : ℕ) = 2 by decide, h] at ht
  exact ht (isAlgebraic_algebraMap q)
