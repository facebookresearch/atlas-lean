/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomialDigitResidues

open MetaMathlibExt

example : (10 : ℕ).centralBinom % 3 = 1 := by
  apply (ZMod.natCast_eq_natCast_iff' _ 1 3).mp
  exact (central_binom_mod_three_digits 10).trans (by decide +kernel)
