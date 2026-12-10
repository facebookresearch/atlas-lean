/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Minimax

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Convexity

private theorem fix_of_zero {X Y : Type*} (P : RandomizedProtocol X Y) (f : X → Y → Bool)
    (h : ∀ x y, P.error f x y ≤ 0) : ∃ p : Protocol X Y, p.Computes f ∧ p.depth ≤ P.cost := by
  classical
  obtain ⟨p, hp⟩ := P.support_weights_nonempty
  refine ⟨p, fun x y => ?_, Finset.le_sup hp⟩
  by_contra wrong
  have nonneg (q : Protocol X Y) : 0 ≤ P.weights q * errorIndicator q f x y := by
    apply mul_nonneg (P.weights_nonneg _)
    unfold errorIndicator
    split <;> norm_num
  have le := Finset.single_le_sum (fun q _ => nonneg q) hp
  have eq : errorIndicator p f x y = 1 := by simp [errorIndicator, wrong]
  rw [eq, mul_one] at le
  exact (Finsupp.mem_support_iff.mp hp) (le_antisymm (le.trans (h x y)) (P.weights_nonneg p))

/-- **Zero-error randomization does not reduce communication.** For a Boolean function on two
finite input sets, the least worst-case cost of a randomized protocol with zero error on every
input equals the deterministic communication complexity.

Source: Rao and Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft of 2016-02-22, Chapter 3, p. 48 (the zero-error fixing observation); the equality
compares the two minimum costs. -/
theorem randComplexity_zero_eq_commComplexity {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) : randComplexity f 0 = commComplexity f := by
  classical
  obtain ⟨p, hp, hd⟩ := exists_depth_eq_commComplexity f
  have single : ∀ x y, RandomizedProtocol.error (StdSimplex.single p) f x y ≤ 0 := by
    intro x y; simp [RandomizedProtocol.error, errorIndicator, hp x y]
  have cost : RandomizedProtocol.cost (StdSimplex.single p) ≤ p.depth := by
    simp [RandomizedProtocol.cost]
  have wit : ∃ P : RandomizedProtocol X Y, P.cost ≤ commComplexity f ∧ ∀ x y, P.error f x y ≤ 0 :=
    ⟨StdSimplex.single p, cost.trans_eq hd, single⟩
  refine le_antisymm (Nat.sInf_le wit) ?_
  obtain ⟨P, hc, he⟩ := Nat.sInf_mem
    (s := {c | ∃ P : RandomizedProtocol X Y, P.cost ≤ c ∧ ∀ x y, P.error f x y ≤ 0})
    ⟨_, wit⟩
  obtain ⟨q, hq, hcost⟩ := fix_of_zero P f he
  exact (commComplexity_le_depth hq).trans (hcost.trans hc)

end MathlibExt.Computability.CommunicationComplexity
