/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Tree.QuartetContrast
import Mathlib.Tactic.NormNum

/-! # Endpoint offsets and a sharp four-point perturbation -/

@[expose] public section

open TreeMetric

private def perturb (i j : ℕ) : ℝ := if i == 0 && j == 2 || i == 1 && j == 3 then 1 else -1

example (u : ℕ → ℝ) : quartetContrast (fun i j => perturb i j + u i + u j) 0 1 2 3 = 2 := by
  rw [quartetContrast_add_offsets]
  norm_num [quartetContrast, perturb]

example (d : ℕ → ℕ → ℝ) (h₁ : d 0 2 = 14) (h₂ : d 1 3 = 18)
    (h₃ : d 0 1 = 8) (h₄ : d 2 3 = 10) : quartetContrast d 0 1 2 3 = 7 := by
  norm_num [quartetContrast, h₁, h₂, h₃, h₄]
