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
# Normal subgroups of a finite `p`-group meet the center

A group of order `p ^ n` is a finite `p`-group, hence nilpotent, and in a nilpotent group every
nontrivial normal subgroup meets the center nontrivially.

Source: Keith Conrad, *Conjugation in a group*, expository notes, Theorem 6.9.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **A nontrivial normal subgroup of a finite p-group meets the center nontrivially.** Let $p$ be
a prime and let $G$ be a group of order $p^n$ with $n \ge 1$. Let $N$ be a normal subgroup of $G$
with $N \ne \{1\}$. Then $N \cap Z(G) \ne \{1\}$, where $Z(G)$ is the center of $G$.

The hypothesis $n \ge 1$ is the source's; it also follows from $N \ne \{1\}$, so the proof does not
use it.

Source: Keith Conrad, *Conjugation in a group*, expository notes,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/conjclass.pdf>, Theorem 6.9, p. 13. -/
public theorem normal_inf_center_ne_bot_of_card_eq_prime_pow {G : Type*} [Group G] (p n : ℕ)
    [Fact p.Prime] (hG : Nat.card G = p ^ n) (_hn : 1 ≤ n) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) : N ⊓ Subgroup.center G ≠ ⊥ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  exact Group.IsNilpotent.inf_center_ne_bot_of_normal hN

end

end MetaMathlibExt
