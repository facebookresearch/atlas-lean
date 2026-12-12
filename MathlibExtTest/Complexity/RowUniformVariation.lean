/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RowUniformVariation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p : I → Fin 2 → ℝ) (np : ∀ i j, 0 ≤ p i j)
    (ordered : ∀ i, Monotone (p i)) (tot : (∑ i, ∑ j, p i j) = 1) :
    ∃ a : I → ℝ, (∀ i, p i 0 ≤ a i ∧ a i ≤ p i 1) ∧ 2 * (∑ i, a i) = 1 := by
  obtain ⟨k, _, _, a, h, _, eq⟩ := row_uniform_variation 0 p np ordered tot
  fin_cases k
  exact ⟨a, (eq a h).mp rfl, by simpa using h.2⟩
