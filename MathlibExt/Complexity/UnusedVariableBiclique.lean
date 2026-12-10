/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **A shared hidden set for a collection of branching-program blocks.**
Let the candidate program blocks and input variables form finite sets. For each variable
specify the blocks in which no state reads it. Fix natural numbers $k,r$, where $k$ does
not exceed the number $b$ of blocks. If the sum over variables of $\binom{a}{k}$, with $a$
the number of blocks avoiding that variable, is at least $r\binom{b}{k}$, one can select
$k$ distinct blocks and $r$ distinct variables such that none of these blocks reads any
selected variable. Thus these blocks can all be simulated by a player missing precisely
those variables. No minimum size for either finite input type is assumed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 5, Lemma 5.4, p. 65; Chapter 8, proof of Theorem 8.6, p.
103.
The finite incidence criterion is the counting step; the asymptotic size estimate in the
source is not asserted. -/
theorem unused_variable_biclique {B V : Type*} [Fintype B] [Fintype V]
    (avoids : V → Finset B) (k r : ℕ) (hk : k ≤ Fintype.card B)
    (budget : r * (Fintype.card B).choose k ≤ ∑ v, (avoids v).card.choose k) :
    ∃ Q : Finset B, ∃ H : Finset V, Q.card = k ∧ H.card = r ∧ ∀ v ∈ H, Q ⊆ avoids v := by
  classical
  let blocks := (univ : Finset B).powersetCard k
  let common (Q : Finset B) := univ.filter fun v => Q ⊆ avoids v
  have count v : (blocks.filter (fun Q => Q ⊆ avoids v)).card = (avoids v).card.choose k := by
    have e : blocks.filter (fun Q => Q ⊆ avoids v) = (avoids v).powersetCard k := by
      ext Q; simp [blocks,and_comm]
    rw [e,card_powersetCard]
  have sum : ∑ Q ∈ blocks, (common Q).card = ∑ v, (avoids v).card.choose k := by
    calc _ = ∑ Q ∈ blocks, ∑ v : V, if Q ⊆ avoids v then 1 else 0 := by simp [common]
         _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro v _; simpa using count v
  have existsQ : blocks.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨Q,hQ,largest⟩ := blocks.exists_max_image (fun Q => (common Q).card) existsQ
  have total := sum_le_sum (s := blocks) fun Q' hQ' => largest Q' hQ'
  rw [sum,sum_const,nsmul_eq_mul] at total
  have card : blocks.card = (Fintype.card B).choose k := by simp [blocks,card_powersetCard]
  rw [← card,Nat.mul_comm] at budget
  have enough := Nat.le_of_mul_le_mul_left (budget.trans total) existsQ.card_pos
  obtain ⟨H,sub,size⟩ := exists_subset_card_eq enough
  exact ⟨Q,H,(mem_powersetCard.mp hQ).2,size,fun v hv => (mem_filter.mp (sub hv)).2⟩

end MathlibExt.Computability.CommunicationComplexity
