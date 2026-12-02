/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA113213.Statement

open OpenConjectures.NumberTheory.OeisA113213



example : a 1 = 0 := by decide
example : a 3 = 3 := by decide
example : a 4 = 3 := by decide

example (h : cubicPrimeGapBound) : ∃ N, ∀ n ≥ N, ∃ m, (2^n-m).Prime ∧ (2^n+m).Prime := by
  exact Filter.eventually_atTop.mp h.1


example (h : cubicPrimeGapBound) : ∃ c : ℝ, ∃ N, ∀ n ≥ N,
    ‖(a n : ℝ)‖ ≤ c * ‖(n^3 : ℝ)‖ := by
  obtain ⟨c, hc⟩ := h.2.bound
  exact ⟨c, Filter.eventually_atTop.mp hc⟩

example : a 0 = 0 := by decide
