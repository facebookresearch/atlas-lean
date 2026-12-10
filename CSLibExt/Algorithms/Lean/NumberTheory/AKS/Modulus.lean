/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The AKS modulus

The search of `aksR` succeeds: for `n ≥ 2` it returns an AKS modulus `r` with
`2 ≤ r ≤ size n ^ 5 + 3`, and a coprime AKS modulus has multiplicative order of `n` above
`size n ^ 2`.
-/

public section

namespace Cslib.Algorithms.Lean.AKS

theorem two_le_aksR (n : ℕ) : 2 ≤ aksR n := by
  sorry

theorem aksR_le {n : ℕ} (hn : 2 ≤ n) : aksR n ≤ Nat.size n ^ 5 + 3 := by
  sorry

theorem isGoodModulus_aksR {n : ℕ} (hn : 2 ≤ n) : IsGoodModulus n (aksR n) := by
  sorry

theorem size_sq_lt_orderOf {n r : ℕ} (hr : 2 ≤ r) (hcop : n.Coprime r)
    (hg : IsGoodModulus n r) : Nat.size n ^ 2 < orderOf (n : ZMod r) := by
  sorry

end Cslib.Algorithms.Lean.AKS
