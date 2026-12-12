/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.CyclicOrderPQ
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

namespace MathlibExt.GroupTheory.GroupsOfOrderThirtyWanted

/-- **Classification of groups of order 30.** Write $C_n$ for the additive group of
$\mathbb{Z}/n\mathbb{Z}$ written multiplicatively, with generator the residue class of $1$.
Let $a = (1 \bmod 3, 1)$ and $b = (1, 1 \bmod 5)$ in $C_3 \times C_5$, and let $c$ generate
$C_2$. Every homomorphism $C_2 \to \operatorname{Aut}(C_3 \times C_5)$ is determined by its
value at $c$. There are exactly four, indexed by $(\varepsilon,\delta) \in \{1,-1\}^2$, with
$\theta(c)(a)=a^\varepsilon$ and $\theta(c)(b)=b^\delta$; `false` represents $+1$ and `true`
represents $-1$. Their semidirect products have order $30$, are pairwise nonisomorphic, and
have centres of orders $30$, $3$, $5$, $1$ for $(1,1)$, $(1,-1)$, $(-1,1)$, $(-1,-1)$,
respectively. Every group of order $30$ is isomorphic to one of them.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01 (2025), Example 5.15, pp. 82–83; p. 13 for cyclic-group notation. -/
public theorem_wanted groups_of_order_thirty_classification :
    let C (n : ℕ) := Multiplicative (ZMod n)
    let a : C 3 × C 5 := (Multiplicative.ofAdd 1, 1)
    let b : C 3 × C 5 := (1, Multiplicative.ofAdd 1)
    let c : C 2 := Multiplicative.ofAdd 1
    ∃ θ : Bool × Bool → (C 2 →* MulAut (C 3 × C 5)),
      let S (i : Bool × Bool) := SemidirectProduct (C 3 × C 5) (C 2) (θ i)
      (∀ φ ψ : C 2 →* MulAut (C 3 × C 5), φ c = ψ c → φ = ψ) ∧
      Function.Bijective θ ∧
      (∀ ε δ : Bool,
        θ (ε, δ) c a = a ^ (if ε then (-1 : ℤ) else 1) ∧
        θ (ε, δ) c b = b ^ (if δ then (-1 : ℤ) else 1)) ∧
      (∀ i : Bool × Bool, Nat.card (S i) = 30) ∧
      Nat.card (Subgroup.center (S (false, false))) = 30 ∧
      Nat.card (Subgroup.center (S (false, true))) = 3 ∧
      Nat.card (Subgroup.center (S (true, false))) = 5 ∧
      Nat.card (Subgroup.center (S (true, true))) = 1 ∧
      (∀ i j : Bool × Bool, i ≠ j → ¬ Nonempty (S i ≃* S j)) ∧
      (∀ (G : Type*) [Group G], Nat.card G = 30 → ∃ i : Bool × Bool, Nonempty (G ≃* S i))

end MathlibExt.GroupTheory.GroupsOfOrderThirtyWanted
