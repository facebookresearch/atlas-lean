/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.Prime
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinPrimeSymmetry
meta import Mathlib.Tactic.Linter.Style -- shake: keep

/-! Checks of the reflection congruence for generalized Motzkin numbers. -/

namespace MetaMathlibExt

-- Count weighted walks from height `h` to zero without visiting a negative height.
private def countFrom (a b : ℤ) : ℕ → ℕ → ℤ
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h =>
    a * countFrom a b n (h + 1) + b * countFrom a b n h +
      if h = 0 then 0 else a * countFrom a b n (h - 1)

-- The reflected index of one at p = 7 is three. Four walks return to height zero.
example : countFrom 1 1 3 0 = 4 ∧ countFrom 1 1 1 0 = 1 := by decide

-- At p = 5 and k = 0, the reflected index is two. These separate the cases
-- a = 0 modulo p and b² − 4a² = 0 modulo p, respectively.
example : countFrom 5 2 2 0 = 29 ∧ countFrom 1 2 2 0 = 5 := by decide

attribute [local irreducible] generalizedMotzkin

private theorem unit_one : generalizedMotzkin 1 1 1 = 1 := by
  have h := congrArg (fun l : List ℤ => l[1]?) generalizedMotzkin_one_one_values
  simpa using h

-- Use the existing value at one, not the definition of the Laurent polynomial.
example : generalizedMotzkin 1 1 3 ≡ 4 [ZMOD 7] := by
  have h := generalizedMotzkin_mod_prime_symmetry 1 1 7 1
    (by norm_num) (by decide) (by decide)
  have h' : generalizedMotzkin 1 1 3 ≡ -3 [ZMOD 7] := by
    simpa only [show ((7 : ℕ) : ℤ) = 7 by decide, show (7 : ℕ) - 3 - 1 = 3 by decide,
      show ((7 : ℕ) - 3) / 2 - 1 = 1 by decide, unit_one, pow_one, mul_one,
      show (1 : ℤ) ^ 2 - 4 * (1 : ℤ) ^ 2 = -3 by decide] using h
  exact h'.trans (by decide)

-- The reflection remains stated when the off-center coefficient is zero modulo p.
example : generalizedMotzkin 5 2 2 ≡ -96 * generalizedMotzkin 5 2 0 [ZMOD 5] := by
  have h := generalizedMotzkin_mod_prime_symmetry 5 2 5 0
    (by norm_num) (by decide) (by decide)
  exact h

end MetaMathlibExt
