/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LuckyCarBoundaryCounts
import Mathlib.Tactic.NormNum

/-! # Endpoint tests for the four lucky-car counts -/

open MetaMathlibExt MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

-- When n = 1 all four sides refer to the same lucky car. The lowest-spot formula
-- contains 2⁻¹ and cannot be tested faithfully with truncated natural exponents.
example : (q 1 0 0 : ℚ) = 1 := by
  have h := (q_boundary_values 1 (by decide) 0 0).2.2.2
  norm_num at h ⊢
  exact h

-- Independent evaluation of the greedy parking rule, not of the four claimed formulas.
private def entry (i j : Fin 3) : ℕ :=
  (Finset.univ.filter fun f : Fin 3 → Fin 3 =>
    IsParkingFunction 3 f ∧ f i = j ∧ parkSpots f i = f i).card

example : entry 2 1 = 2 ∧ entry 0 1 = 5 ∧ entry 1 2 = 3 ∧ entry 1 0 = 5 := by decide

-- The two opposite corners require negative exponents on a base of one.
example : (q 3 2 0 : ℚ) = 3 ∧ (q 3 2 2 : ℚ) = 3 := by
  constructor
  · have h := (q_boundary_values 3 (by decide) 0 0).1
    norm_num at h ⊢
    exact h
  · have h := (q_boundary_values 3 (by decide) 0 2).1
    norm_num at h ⊢
    exact h
