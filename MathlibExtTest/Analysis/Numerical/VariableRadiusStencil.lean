/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.Analysis.Numerical.VariableRadiusStencil

open scoped BigOperators
open MathlibExt.Numerical.CFL

private def radius (n : ℕ) : ℕ := n + 1

private def move (n : ℕ) (u : ℤ → ℤ) (j : ℤ) : ℤ := u (j + (radius n : ℤ))

private theorem move_local (n : ℕ) : IsLocalStencil (fun j k : ℤ => j + k) (radius n) (move n) := by
  intro u v j agree
  exact agree (radius n : ℤ) (abs_of_nonneg (by positivity : 0 ≤ (radius n : ℤ))).le

private def spike (index j : ℤ) : ℤ := if j = index then 1 else 0

-- The first two updates have radii one and two, so an initial change at four cannot reach zero.
example : advance move 2 (spike 4) 0 = advance move 2 (fun _ => 0) 0 := by
  apply (advance_isLocalStencil_sum (fun j k : ℤ => j + k) add_zero add_assoc
    radius move move_local 2) _ _ 0
  intro k hk
  have hr : (∑ m ∈ Finset.range 2, radius m) = 3 := by decide
  rw [hr] at hk
  have hlt : k < 4 := lt_of_le_of_lt ((le_abs_self k).trans hk) (by decide)
  simp [spike, ne_of_lt hlt]

-- The sum is attained: a change exactly three cells away does reach zero.
example : advance move 2 (spike 3) 0 = 1 := by
  norm_num [advance, move, radius, spike]
