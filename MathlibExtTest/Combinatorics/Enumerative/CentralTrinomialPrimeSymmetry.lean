/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CentralTrinomialPrimeSymmetry
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Independent constant-term counts and clients of the modular reflection theorem. -/

open MetaMathlibExt

-- Choose the positions of the j positive steps, then those of the j negative steps.
private def constantTermCount (a b : ℤ) (n : ℕ) : ℤ :=
  ((List.range (n / 2 + 1)).map fun j =>
    (n.choose j : ℤ) * ((n - j).choose j : ℤ) * a ^ (2 * j) * b ^ (n - 2 * j)).sum

example : (constantTermCount 1 1 1, constantTermCount 1 1 5) = (1, 51) := by decide +kernel

-- At k = 1 the exponent is two, and replacing it by either one or three changes the residue.
example : constantTermCount 1 1 5 ≡ (-3 : ℤ) ^ 2 * constantTermCount 1 1 1 [ZMOD 7] := by
  decide +kernel

-- For zero discriminant the coefficient off the middle vanishes, but the middle need not.
example : (constantTermCount 1 2 5, constantTermCount 1 2 3) = (252, 20) := by decide +kernel
example : constantTermCount 1 2 5 ≡ 0 [ZMOD 7] := by decide +kernel
example : ¬ (constantTermCount 1 2 3 ≡ 0 [ZMOD 7]) := by decide +kernel

example : centralTrinomial 1 1 5 ≡ (-3 : ℤ) ^ 2 * centralTrinomial 1 1 1 [ZMOD 7] := by
  simpa only [show ((7 : ℕ) : ℤ) = 7 by rfl,
    show (7 : ℕ) - 1 - 1 = 5 by decide, show (7 : ℕ) - 1 = 6 by decide,
    show 6 / 2 - 1 = 2 by decide, show (1 : ℤ) ^ 2 - 4 * 1 ^ 2 = -3 by decide] using
    centralTrinomial_mod_prime_symmetry 1 1 7 1 (by norm_num) (by decide) (by decide)

example : centralTrinomial 1 2 5 ≡ 0 [ZMOD 7] := by
  simpa only [show ((7 : ℕ) : ℤ) = 7 by rfl,
    show (7 : ℕ) - 1 - 1 = 5 by decide, show (7 : ℕ) - 1 = 6 by decide,
    show 6 / 2 - 1 = 2 by decide, show (2 : ℤ) ^ 2 - 4 * 1 ^ 2 = 0 by decide,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
    centralTrinomial_mod_prime_symmetry 1 2 7 1 (by norm_num) (by decide) (by decide)
