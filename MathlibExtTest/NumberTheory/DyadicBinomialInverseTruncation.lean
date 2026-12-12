/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicBinomialInverseTruncation

open MetaMathlibExt Finset

example : (∑' n : ℕ, Ring.choose (2 ^ 2 : ℚ_[2])⁻¹ n * (80 : ℚ_[2]) ^ n) = -3 := by
  have H := (sharp_truncation_errors_for_the_dyadic_binomial_inverse_to_every_two_power
    2 (by decide)).2.2.2
  convert H using 3; norm_num
