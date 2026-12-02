/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.SumOfThreeCubesIff.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.SumOfThreeCubesIff

-- Fixed integer witnesses keep the test domain independent of the candidate definition.
example : IsSumOfThreeCubes (0 : ℤ) := ⟨0, 0, 0, by decide⟩
example : IsSumOfThreeCubes (-1 : ℤ) := by
  have integer_representation : ∃ x y z : ℤ, (-1 : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 :=
    ⟨-1, 0, 0, by decide⟩
  exact integer_representation
example : ¬ ∃ x y z : ℕ, (-1 : ℤ) = (x : ℤ) ^ 3 + (y : ℤ) ^ 3 + (z : ℤ) ^ 3 := by
  rintro ⟨x, y, z, h⟩
  have hx : 0 ≤ (x : ℤ) ^ 3 := pow_nonneg (Int.natCast_nonneg x) _
  have hy : 0 ≤ (y : ℤ) ^ 3 := pow_nonneg (Int.natCast_nonneg y) _
  have hz : 0 ≤ (z : ℤ) ^ 3 := pow_nonneg (Int.natCast_nonneg z) _
  omega
example : IsSumOfThreeCubes (2 : ℤ) := ⟨1, 1, 0, by decide⟩
example : Int.ModEq 9 (-4) 5 := by decide
example : Int.ModEq 9 (-5) 4 := by decide

-- Both logical directions are required at fixed integer arguments.
example (h : three_integer_cubes_iff_allowed_residue) : ¬ IsSumOfThreeCubes (-4 : ℤ) := by
  have characterization : IsSumOfThreeCubes (-4 : ℤ) ↔
      ¬ (Int.ModEq 9 (-4) 4 ∨ Int.ModEq 9 (-4) 5) := h (-4)
  intro hw
  exact Iff.mp characterization hw (Or.inr (by decide))
example (h : three_integer_cubes_iff_allowed_residue) : IsSumOfThreeCubes (3 : ℤ) := by
  have characterization : IsSumOfThreeCubes (3 : ℤ) ↔
      ¬ (Int.ModEq 9 3 4 ∨ Int.ModEq 9 3 5) := h 3
  exact Iff.mpr characterization (by decide)
