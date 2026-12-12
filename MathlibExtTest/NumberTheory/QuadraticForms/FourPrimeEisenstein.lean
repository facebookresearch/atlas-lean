/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.FourPrimeEisenstein
import Mathlib.Tactic.NormNum.Prime

-- For p=13, L=-5 and M=1 give 52=25+27. The negative sign is needed for L≡1 mod 3.
example : (4 * 13 : ℤ) = (-5) ^ 2 + 27 * 1 ^ 2 ∧ (-5 : ℤ) ≡ 1 [ZMOD 3] := by decide

example : ∃ L M : ℤ, 4 * 13 = L ^ 2 + 27 * M ^ 2 ∧ L ≡ 1 [ZMOD 3] :=
  Nat.Prime.four_mul_eq_sq_add_twentySeven_mul_sq (p := 13) (by decide) (by decide)
