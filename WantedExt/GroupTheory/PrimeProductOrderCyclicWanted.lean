/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

namespace MathlibExt.GroupTheory.PrimeProductOrderCyclicWanted

/-- If `p < q` are primes and `p ∤ q - 1`, every group of order `p * q` is cyclic and
isomorphic both to `C_q × C_p` and to `C_{pq}`. Here `C_n` is represented by
`Multiplicative (ZMod n)`.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Example 5.14, p. 82;
p. 13 for the notation `C_n`. -/
public theorem_wanted primeProductOrderCyclic_holds
    (G : Type*) [Group G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hnot_dvd : ¬ p ∣ q - 1) (hcard : Nat.card G = p * q) :
    IsCyclic G ∧
      Nonempty (G ≃* (Multiplicative (ZMod q) × Multiplicative (ZMod p))) ∧
      Nonempty (G ≃* Multiplicative (ZMod (p * q)))

end MathlibExt.GroupTheory.PrimeProductOrderCyclicWanted
