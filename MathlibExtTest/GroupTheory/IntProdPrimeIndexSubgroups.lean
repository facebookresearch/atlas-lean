/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.IntProdPrimeIndexSubgroups

open AddSubgroup

/-- For prime `p`, `ℤ × ℤ` has exactly `p + 1` subgroups of index `p`. -/
example (p : ℕ) [Fact p.Prime] :
    Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = p} = p + 1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_primeIndexOfIntProd p)),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- `(3, 1)` lies in the index-`5` subgroup for `k = 3`, but not in the one for `k = 2`. -/
example : ((3, 1) : ℤ × ℤ) ∈ primeIndexOfIntProd 5 (some 3) ∧
    ((3, 1) : ℤ × ℤ) ∉ primeIndexOfIntProd 5 (some 2) := by
  simp only [mem_primeIndexOfIntProd_some]
  decide
