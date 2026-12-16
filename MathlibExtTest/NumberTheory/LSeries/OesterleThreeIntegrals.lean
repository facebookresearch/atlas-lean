/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleThreeIntegrals

/-!
# The three integrals bound the dominating integral of `J(U*)`: API checks
-/

@[expose] public section

open MetaMathlibExt

/-- The hypotheses for `R = {x² + xy + y²}`, of discriminant `-3`. -/
example : ∀ q ∈ ({(1, 1, 1)} : Finset (ℤ × ℤ × ℤ)),
    0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -3 := by
  simp

#check @dominatingIntegral_le_threeIntegrals

example := dominatingIntegral_le_threeIntegrals {(1, 1, 1)} (d := 3) (by norm_num) (by simp)
  (M := 1) one_pos (U := 1) one_pos (σ := 2) one_lt_two

#check @MetaMathlibExt.dominatingIntegral_le_threeIntegrals_of_reducedForms
