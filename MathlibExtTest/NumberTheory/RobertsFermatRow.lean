/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobertsFermatRow

-- Row 5 is 110011 in binary, the product of the zeroth and second Fermat numbers.
example : ∑ k ∈ Finset.range 6, 2^k * ((5 : ℕ).choose k % 2) = 51 := by
  rw [show 6 = 5 + 1 by rfl, Nat.sum_choose_parity_bits_eq_prod_fermatNumber]
  decide
