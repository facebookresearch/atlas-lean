/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.NumberTheory.InitialRepetitionsC8TwoPowParity

/-! # Tests for $c_8$ on progressions modulo powers of two -/

open MetaMathlibExt

-- At k = 1 and n = 0 the three residues r are 3, 2 and 4. Check parity by computing
-- that 46, 31 and 61 are nonsquares in ℕ, independently of the progression theorem.
example : Even (initialRepetitionsC8 3) ∧ Even (initialRepetitionsC8 2) ∧
    Even (initialRepetitionsC8 4) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact initialRepetitionsC8_even_of_not_isSquare _ (by norm_num)

-- For k = 2 the paper gives residues 9 and 5 modulo 16 and 29 modulo 32.
-- Use the public theorem at n = 1 in each progression.
example : Even (initialRepetitionsC8 25) ∧ Even (initialRepetitionsC8 21) ∧
    Even (initialRepetitionsC8 61) :=
  ⟨(initialRepetitionsC8_two_pow_mul_add_even 2 1 9 (by decide)).1 (by decide) (by decide),
   (initialRepetitionsC8_two_pow_mul_add_even 2 1 5 (by decide)).2.1 (by decide) (by decide),
   (initialRepetitionsC8_two_pow_mul_add_even 2 1 29 (by decide)).2.2 (by decide) (by decide)⟩
