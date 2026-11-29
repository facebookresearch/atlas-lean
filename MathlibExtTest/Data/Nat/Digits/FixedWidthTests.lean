/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.Digits.FixedWidth

-- The four low-first positions of 560 are 0, 6, 5, 0. The last one is padding.
example : ∑ j : Fin 4, ((10 : ℕ).digits 560).getD j 0 * 10 ^ (j : ℕ) = 560 := by decide

example : ∑ j : Fin 0, ((2 : ℕ).digits 0).getD j 0 * 2 ^ (j : ℕ) = 0 := by decide

-- Client: a ternary numeral with an internal zero and a leading zero.
example : ∑ j : Fin 4, ((3 : ℕ).digits 19).getD j 0 * 3 ^ (j : ℕ) = 19 :=
  Nat.sum_getD_digits_mul_pow (by decide) (by decide)
