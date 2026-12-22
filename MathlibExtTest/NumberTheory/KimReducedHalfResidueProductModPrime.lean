/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KimReducedHalfResidueProductModPrime

open MetaMathlibExt Finset

example [Fact (Nat.Prime 7)] [Fact (Nat.Prime 13)] :
    (∏ a ∈ (Icc 1 45).filter (fun i : ℕ ↦ i.Coprime 91), (a : ZMod 7)) = 6 := by
  have h := kim_reduced_half_residue_product_mod_prime 7 13 (by decide) (by decide) (by decide)
  exact h.trans (by decide +revert +kernel)
