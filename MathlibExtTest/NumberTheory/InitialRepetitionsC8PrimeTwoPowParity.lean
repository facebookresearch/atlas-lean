/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.InitialRepetitionsC8PrimeTwoPowParity

/-! # Tests for $c_8'$ on progressions modulo powers of two -/

open MetaMathlibExt

-- The three progressions explicitly listed after Corollary 3, with `k = 2` and arbitrary `n`.
example (n : ℕ) : Even (initialRepetitionsC8Prime (16 * n + 12)) :=
  (initialRepetitionsC8Prime_two_pow_mul_add_even 2 n 12 (by decide)).1 (by decide) (by decide)

example (n : ℕ) : Even (initialRepetitionsC8Prime (16 * n + 8)) :=
  (initialRepetitionsC8Prime_two_pow_mul_add_even 2 n 8 (by decide)).2.1 (by decide) (by decide)

example (n : ℕ) : Even (initialRepetitionsC8Prime (32 * n + 16)) :=
  (initialRepetitionsC8Prime_two_pow_mul_add_even 2 n 16 (by decide)).2.2 (by decide) (by decide)

-- At `k = 1`, the first branch uses the signed residue `2 - 4`.
example : Even (initialRepetitionsC8Prime 2) :=
  (initialRepetitionsC8Prime_two_pow_mul_add_even 1 0 2 (by decide)).1 (by decide) (by decide)
