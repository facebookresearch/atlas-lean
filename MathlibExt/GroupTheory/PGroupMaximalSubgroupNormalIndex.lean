/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Maximal subgroups of a finite `p`-group

A group of order `p ^ n` is a finite `p`-group, hence nilpotent, so its maximal subgroups have
index `p` (`IsPGroup.isCoatom_iff_index_eq_prime`); a subgroup whose index is the smallest prime
factor of the order is normal (`Subgroup.normal_of_index_eq_minFac_card`).

Source: Keith Conrad, *Subgroup series II*, expository notes, Theorem 2.2(2).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The maximal subgroups of a finite p-group are normal of index p.** Let $p$ be a prime and
let $G$ be a group of order $p^n$ for some integer $n \ge 0$. Let $M$ be a maximal subgroup of $G$,
that is, a subgroup $M \ne G$ such that the only subgroups of $G$ containing $M$ are $M$ and $G$.
Then $M$ is a normal subgroup of $G$ and its index $[G : M]$ is $p$. When $n = 0$ the group $G$ has
no maximal subgroup and the statement is empty.

Source: Keith Conrad, *Subgroup series II*, expository notes,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries2.pdf>, Theorem 2.2(2), p. 2. -/
public theorem normal_and_index_eq_of_isCoatom_of_card_eq_prime_pow {G : Type*} [Group G]
    (p n : ℕ) [Fact p.Prime] (hG : Nat.card G = p ^ n) (M : Subgroup G) (hM : IsCoatom M) :
    M.Normal ∧ M.index = p := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero n hp.ne_zero)
  have : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have hindex : M.index = p := ((IsPGroup.of_card hG).isCoatom_iff_index_eq_prime).mp hM
  have hn : n ≠ 0 := by
    rintro rfl
    have hdvd := Subgroup.index_dvd_card M
    rw [hindex, hG, pow_zero] at hdvd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdvd)
  refine ⟨Subgroup.normal_of_index_eq_minFac_card ?_, hindex⟩
  rw [hG, Nat.Prime.pow_minFac hp hn, hindex]

end

end MetaMathlibExt
