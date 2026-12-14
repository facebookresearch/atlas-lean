/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ValueFibersOfGausssQuinticOverThe241AdicIntegers

open MetaMathlibExt

example : ∃ x : ℤ_[241], x ^ 5 - 20 * x ^ 4 - 86 * x ^ 3 - 98 * x ^ 2 + 80 * x + 3 = 0 ∧
    PadicInt.toZModPow 3 x = ((4 + 241 * 192 + 241 ^ 2 * 221 : ℕ) : ZMod (241 ^ 3)) :=
  gauss_quintic_three_digits_of_zeros.2 (2 : Fin 5)
