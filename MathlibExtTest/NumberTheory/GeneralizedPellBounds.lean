/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedPellBounds
import Mathlib.Tactic.NormNum.IsSquare

-- Use the square of the unit 8 + 3√7 rather than the fundamental unit itself.
example : ∃ X Y : ℤ, X ^ 2 - 7 * Y ^ 2 = 29 ∧
    |(Y : ℝ)| < Real.sqrt (29 * (127 + 48 * Real.sqrt 7)) / (2 * Real.sqrt 7) := by
  let ε := Pell.Solution₁.mk (d := 7) 127 48 (by decide)
  obtain ⟨k, X, Y, hN, _, _, _, h⟩ := Pell.exists_bounded_generalized_solution
    (d := 7) (N := 29) (by decide) (by norm_num) ε (by decide) (by decide) (by decide)
    (x := 6) (y := 1) (by decide)
  exact ⟨X, Y, hN, (h (by decide)).1.trans_lt (h (by decide)).2⟩

-- Norm −1 and a negative real embedding are both in the domain.
example : ∃ X Y : ℤ, X ^ 2 - 2 * Y ^ 2 = -1 ∧
    ∃ k : ℤ, (-1 : ℝ) - Real.sqrt 2 = (X + Y * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ k := by
  let ε := Pell.Solution₁.mk (d := 2) 3 2 (by decide)
  obtain ⟨k, X, Y, hN, he, _⟩ := Pell.exists_bounded_generalized_solution
    (d := 2) (N := -1) (by decide) (by norm_num) ε (by decide) (by decide) (by decide)
    (x := -1) (y := -1) (by decide)
  refine ⟨X, Y, hN, k, ?_⟩
  simpa [ε, sub_eq_add_neg] using he
