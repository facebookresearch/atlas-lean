/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup

/-!
# Normal subgroups of every order in a group of prime power order

A group of order `p ^ n` is a finite `p`-group, hence nilpotent, and a finite nilpotent group has
a normal subgroup of every order dividing its own.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Corollary 4.17.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **A group of order $p^n$ has a normal subgroup of order $p^m$ for each $m \le n$.** Let $p$ be
a prime, let $n \ge 0$ be an integer and let $G$ be a group of order $p^n$. Then for every integer
$m$ with $0 \le m \le n$, the group $G$ has a normal subgroup of order $p^m$.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Corollary 4.17, p. 63. -/
public theorem exists_normal_subgroup_card_eq_prime_pow {G : Type*} [Group G] (p n : ℕ)
    [Fact p.Prime] (hG : Nat.card G = p ^ n) (m : ℕ) (hm : m ≤ n) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ m := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨H, hcard, hnormal⟩ :=
    Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := G) (n := p ^ m)
      (hG ▸ pow_dvd_pow p hm)
  exact ⟨H, hnormal, hcard⟩

end

end MetaMathlibExt
