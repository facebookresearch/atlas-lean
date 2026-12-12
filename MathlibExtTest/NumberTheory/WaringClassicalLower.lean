/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WaringClassicalLower

example : IsLeast {s : ℕ | ∃ x : Fin s → ℕ, ∑ i, (x i) ^ 6 = 703} 73 :=
  Nat.isLeast_waring_witness 6 (by decide)

#print axioms Nat.isLeast_waring_witness
#print axioms Nat.waring_lower_bound
#print axioms Nat.isLeast_fourth_powers_79
