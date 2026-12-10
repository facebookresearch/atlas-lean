/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The main AKS theorem

If `n ≥ 2` has a prime factor `p > r`, `n` is coprime to `r`, the order of `n` modulo `r`
exceeds `size n ^ 2`, and every AKS congruence with `1 ≤ a ≤ congBound n r` holds, then `n` is
a power of `p` (Agrawal, Kayal and Saxena, Lemmas 4.4 to 4.9).
-/

public section

namespace Cslib.Algorithms.Lean.AKS

theorem eq_prime_pow_of_congruences {n r p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ∣ n)
    (hrp : r < p) (hcop : n.Coprime r) (hord : Nat.size n ^ 2 < orderOf (n : ZMod r))
    (hcong : ∀ a ∈ Finset.Icc 1 (congBound n r), CongHolds n r a) :
    ∃ k : ℕ, n = p ^ k := by
  sorry

end Cslib.Algorithms.Lean.AKS
