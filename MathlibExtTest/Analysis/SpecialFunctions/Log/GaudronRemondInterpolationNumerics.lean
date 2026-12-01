/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondInterpolationNumerics

open Real
open scoped Nat

-- The sequence `u_S = 4^S (S - 1)!² / (2S - 1)!` itself, with `u_1 = 4` and `u_3 = 32/15`.
example : (fun S : ℕ ↦ 4 ^ S * ((S - 1)! : ℝ) ^ 2 / ((2 * S - 1)! : ℝ)) 1 = 4 := by
  norm_num [Nat.factorial]

example : (fun S : ℕ ↦ 4 ^ S * ((S - 1)! : ℝ) ^ 2 / ((2 * S - 1)! : ℝ)) 3 ≤ 8 / 3 :=
  (GaudronRemond.interpolation_numerics _ fun _ _ ↦ rfl).1.2.2.1 3 (by norm_num) |>.trans
    (GaudronRemond.interpolation_numerics _ fun _ _ ↦ rfl).1.2.2.2.1.le

-- The ratio for every `S ≥ 1`, in the form `u_S / u_(S+1) = (2S + 1) / (2S)`.
example (u : ℕ → ℝ)
    (hu : ∀ S, 1 ≤ S → u S = 4 ^ S * ((S - 1)! : ℝ) ^ 2 / ((2 * S - 1)! : ℝ))
    (S : ℕ) (hS : 1 ≤ S) : u S / u (S + 1) = (2 * S + 1 : ℝ) / (2 * S) := by
  rw [(GaudronRemond.interpolation_numerics u hu).1.1 S hS]
  have : (0 : ℝ) < S := by exact_mod_cast hS
  field_simp

-- The bound with `4^(-S)` at `S = 2`: `sh π / (6π) ≤ (8 sh π / (3π)) / 16`.
example : ((1 : ℕ)! : ℝ) ^ 2 * sinh π / (π * ((3 : ℕ)! : ℝ)) ≤
    8 * sinh π / (3 * π) * (4 : ℝ) ^ (-(2 : ℤ)) :=
  (GaudronRemond.interpolation_numerics _ fun _ _ ↦ rfl).1.2.2.2.2 2 le_rfl

-- The two numerical estimates.
example : 8 * sinh π / (3 * π) ≤ 10 :=
  (GaudronRemond.interpolation_numerics _ fun _ _ ↦ rfl).2.1

example : sinh π / cos (π / 12) ≤ 12 :=
  (GaudronRemond.interpolation_numerics _ fun _ _ ↦ rfl).2.2
