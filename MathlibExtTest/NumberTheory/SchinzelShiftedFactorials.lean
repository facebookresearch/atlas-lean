/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchinzelShiftedFactorials

import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- Denominator two is allowed: integer factorials alone are not the theorem.
example : {n : ℕ | ∃ C : ℕ, 1 < C ∧ ¬C.Prime ∧ (1/2:ℚ)*n.factorial+1=C}.Infinite :=
  schinzel_infinite_composite_shifted_factorials (by norm_num)

-- With i=0, p=7, r=s=3, both sides of the reflection are divisible by seven.
example : (7:ℤ) ∣ 3 * (6:ℕ).factorial + 3 := by
  exact (weighted_factorial_reflection (p := 7) (i := 0) (by decide) (by decide) 3 3).mp
    (by norm_num)
