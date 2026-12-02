/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA11545GalperinInterval.Statement

open OpenConjectures.NumberTheory.OeisA11545GalperinInterval


example : Real.pi / Real.arctan (1 : ℝ) = 4 := by
  rw [Real.arctan_one]
  field_simp
example (h : galperinIntervalsIntegerFree) (n : ℕ) (k : ℤ)
    (hl : Real.pi * (10 : ℝ)^n < (k:ℝ)) : ¬ ((k:ℝ) < Real.pi / Real.arctan (1/(10:ℝ)^n)) := by
  intro hu
  exact h n ⟨k, hl, hu⟩
