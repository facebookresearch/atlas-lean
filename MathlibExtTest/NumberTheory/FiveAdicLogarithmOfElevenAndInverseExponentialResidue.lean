/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiveAdicLogarithmOfElevenAndInverseExponentialResidue

open MetaMathlibExt PadicInt

example [Fact (Nat.Prime 5)] : ∃ z : ℤ_[5], (z : ℚ_[5]) = NormedSpace.log 11 ∧
    toZModPow 5 z = 85 :=
  five_adic_logarithm_of_eleven_and_inverse_exponential_residue.2.2.2.2.1
