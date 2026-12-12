/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoAdicExponentialOfFourModulo128

open MetaMathlibExt PadicInt

example : ∃ z : ℤ_[2], (z : ℚ_[2]) = NormedSpace.exp 4 ∧ toZModPow 7 z = 77 :=
  two_adic_exponential_of_four_modulo_128.2.2.2.2
