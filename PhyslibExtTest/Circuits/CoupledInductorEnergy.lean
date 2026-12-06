/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.CoupledInductorEnergy
import Mathlib.Tactic.NormNum

open WantedExt.Physics

namespace PhyslibExtTest.Circuits.CoupledInductorEnergy

local notation "U[" L₁ ", " L₂ ", " M "]" =>
  fun I₁ I₂ : ℝ => 1 / 2 * L₁ * I₁ ^ 2 + 1 / 2 * L₂ * I₂ ^ 2 + M * I₁ * I₂

-- Strictly inside the bound, either current axis is allowed, and only the origin is excluded.
example (I₁ I₂ : ℝ) (h : (I₁, I₂) ≠ (0, 0)) : 0 < U[2, 3, -1] I₁ I₂ :=
  (coupledInductors_energy 2 3 (-1)).1.mpr (by norm_num) I₁ I₂ h

example : U[2, 3, -1] 0 0 = 0 := by norm_num

example : (0 : ℝ) < 3 :=
  (coupledInductors_energy 2 3 (-1)).2.1 (by norm_num)

-- A negative mutual inductance gives a signed normalized coefficient.
example : |(-1 : ℝ)| < √((2 : ℝ) * 3) ∧
    ∃ k : ℝ, -1 < k ∧ k < 1 ∧ -1 = k * √((2 : ℝ) * 3) :=
  (coupledInductors_energy 2 3 (-1)).2.2.2.1 (by norm_num)

-- Determinant equality with nonzero mutual inductance is semidefinite, not definite.
example (I₁ I₂ : ℝ) : 0 ≤ U[1, 4, -2] I₁ I₂ :=
  (coupledInductors_energy 1 4 (-2)).2.2.2.2.mpr (by norm_num) I₁ I₂

example : ¬ (∀ I₁ I₂ : ℝ, (I₁, I₂) ≠ (0, 0) → 0 < U[1, 4, -2] I₁ I₂) := by
  rw [(coupledInductors_energy 1 4 (-2)).1]
  norm_num

example : U[1, 4, -2] 2 1 = 0 := by norm_num

-- A zero first diagonal is allowed if the mutual term also vanishes.
example (I₁ I₂ : ℝ) : 0 ≤ U[0, 3, 0] I₁ I₂ :=
  (coupledInductors_energy 0 3 0).2.2.2.2.mpr (by norm_num) I₁ I₂

-- With nonzero mutual inductance the same diagonal admits negative energy.
example : ¬ (∀ I₁ I₂ : ℝ, 0 ≤ U[0, 3, 2] I₁ I₂) := by
  rw [(coupledInductors_energy 0 3 2).2.2.2.2]
  norm_num

example : U[0, 3, 2] (-1) 1 = -(1 / 2) := by norm_num

-- Completing the square requires a nonzero first diagonal, not a positive one.
example (I₁ I₂ : ℝ) :
    U[-2, 1, 3] I₁ I₂ = 1 / 2 * (-2) * (I₁ + 3 / (-2) * I₂) ^ 2 +
      1 / 2 * (1 - 3 ^ 2 / (-2)) * I₂ ^ 2 :=
  (coupledInductors_energy (-2) 1 3).2.2.1 (by norm_num) I₁ I₂

end PhyslibExtTest.Circuits.CoupledInductorEnergy
