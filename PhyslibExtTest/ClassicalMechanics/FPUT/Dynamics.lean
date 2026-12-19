/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.FPUT.Dynamics
import Mathlib.Tactic.NormNum

/-! # Solution and mode-energy tests -/

open FPUT Set

-- An anharmonic chain with a negative cubic coefficient still has global solutions.
example : ∃ q p, q 0 = (![1, -1] : Fin 2 → ℝ) ∧ p 0 = ![0, 4] ∧
    IsSolutionOn (-3) 1 univ q p :=
  exists_global_solution (by decide) (Or.inl (by norm_num)) _ _

-- The cubic-only chain need not conserve all harmonic energies at the first nonexceptional size.
example : ∃ ε > (0 : ℝ), ∃ q p : ℝ → Fin 2 → ℝ, IsSolutionOn 1 0 (Ioo (-ε) ε) q p ∧
    ∃ k t, t ∈ Ioo (-ε) ε ∧ modeEnergy (q t) (p t) k ≠ modeEnergy (q 0) (p 0) k :=
  exists_modeEnergy_ne le_rfl (Or.inl one_ne_zero)
