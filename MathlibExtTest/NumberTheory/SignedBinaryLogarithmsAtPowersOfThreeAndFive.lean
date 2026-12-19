/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignedBinaryLogarithmsAtPowersOfThreeAndFive

example : orderOf (2 : ZMod 675) = 180 ∧
    (7 : ZMod 675) = -(2 ^ 115) ∧ (17 : ZMod 675) = 2 ^ 33 := by
  have h := MetaMathlibExt.signed_binary_logarithms_at_powers_of_three_and_five 2 1
  exact ⟨h.2.2.1, by decide +kernel, by decide +kernel⟩
