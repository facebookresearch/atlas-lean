/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the inverse of the potential budget `R`

A concrete price `2` with budget `R(2) = 2 log(4/3)`; the inverse round trip from a concrete budget
and from a concrete price; strict decrease on positive budgets; the boundary budget `0`, which no
price `p > 1` attains; and false controls. -/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

-- The budget of the concrete price `2`.
example : R 2 = 2 * Real.log (4 / 3) := by norm_num [R]

-- Round trip from a concrete price: `R⁻¹(R(2)) = 2`.
example : Rinv (R 2) = 2 := Rinv_R (by norm_num)

-- Round trip from the concrete budget `1`: the inverse price exceeds `1` and has budget `1`.
example : 1 < Rinv 1 ∧ R (Rinv 1) = 1 := ⟨one_lt_Rinv one_pos, R_Rinv one_pos⟩

-- Strict decrease on positive budgets: budgets `1 < 2` give `R⁻¹(2) < R⁻¹(1)`.
example : Rinv 2 < Rinv 1 := Rinv_lt_Rinv one_pos (by norm_num)

-- The same order through concrete prices: the smaller budget `R(3)` has the larger price.
example : Rinv (R 2) < Rinv (R 3) := by
  rw [Rinv_R (by norm_num), Rinv_R (by norm_num)]; norm_num

-- Boundary: the budget `0` is not attained by any price `p > 1`, so the hypothesis `0 < c` of
-- `exists_R_eq` cannot be weakened to `0 ≤ c`.
example : ¬ ∃ p ∈ Ioi (1 : ℝ), R p = 0 := fun ⟨_, hp, h⟩ => (R_pos hp).ne' h

-- False control: the price for budget `1` is not `1` (`R 1 = 0` by Lean's `x / 0 = 0`).
example : Rinv 1 ≠ 1 := by
  intro h
  have := R_Rinv (c := 1) one_pos
  rw [h] at this
  norm_num [R] at this

-- False control: the inverse is not increasing; `Rinv 1 ≤ Rinv 2` fails.
example : ¬ Rinv 1 ≤ Rinv 2 := not_le.mpr (Rinv_lt_Rinv one_pos (by norm_num))
