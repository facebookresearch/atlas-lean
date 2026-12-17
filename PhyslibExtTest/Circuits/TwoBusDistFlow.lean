/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.TwoBusDistFlow

@[expose] public section

open PhyslibExt.Circuits.TwoBusDistFlow

namespace PhyslibExtTest.Circuits.TwoBusDistFlow

-- Check both branches directly against the power balances and the signs of the injections.
example : IsSolution 1 1 1 1 0 (-1 / 2) (1 / 2) 2 (1 / 2) ∧
    IsSolution 1 1 1 1 0 0 1 1 1 := by
  norm_num [IsSolution]

-- At zero injection the algebraic zero-voltage branch survives elimination.
example (v : ℝ) :
    (∃ p₀ q₀ ℓ, IsSolution 1 1 1 0 0 p₀ q₀ v ℓ) ↔ v = 1 ∨ v = 0 := by
  rw [voltage_iff (by norm_num)]
  norm_num

-- A reactive load on a purely reactive line gives a repeated root.
example (v : ℝ) : (∃ p₀ q₀ ℓ, IsSolution 0 1 4 0 (-1) p₀ q₀ v ℓ) ↔ v = 1 := by
  rw [voltage_iff (by norm_num)]
  norm_num

-- Lowering the squared source voltage makes the same load infeasible.
example : ¬ ∃ v p₀ q₀ ℓ, IsSolution 0 1 3 0 (-1) p₀ q₀ v ℓ := by
  rw [solvable_iff (by norm_num)]
  norm_num

-- Both limiting injections in the unit-line example are feasible.
example : ∃ v p₀ q₀ ℓ, IsSolution 1 1 1 ((1 - Real.sqrt 2) / 2) 0 p₀ q₀ v ℓ := by
  rw [unitLine_solvable_iff]
  exact ⟨le_rfl, by linarith [Real.sqrt_nonneg (2 : ℝ)]⟩

example : ∃ v p₀ q₀ ℓ, IsSolution 1 1 1 ((1 + Real.sqrt 2) / 2) 0 p₀ q₀ v ℓ := by
  rw [unitLine_solvable_iff]
  exact ⟨by linarith [Real.sqrt_nonneg (2 : ℝ)], le_rfl⟩

end PhyslibExtTest.Circuits.TwoBusDistFlow
