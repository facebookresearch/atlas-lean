/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **One-round forehead protocol for a binary polynomial.** Partition a collection
of bit variables among $k$ players. A player sees all variables outside their own block.
Suppose the target is a sum modulo two of squarefree monomials, each involving fewer than
$k$ variables; the empty monomial is one. There are $k$ simultaneous one-bit messages whose
sum equals the target on every input. Each message is a function only of the sending player's
visible bits. Empty and unequal blocks are allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Exercise 4.4, p. 61. The exercise asks for $O(d)$
bits in total for a degree-$d$ polynomial in $n$ bits split equally among $d+1$ players. The
simultaneous protocol with one bit per player, its parity decoder, and its validity for arbitrary
block sizes are proved here. -/
theorem polynomial_forehead_protocol {V : Type*} {k : ℕ} (owner : V → Fin k)
    (terms : Finset (Finset V)) (degrees : ∀ S ∈ terms, S.card < k) :
    ∃ msg : (j : Fin k) → ({i : V // owner i ≠ j} → ZMod 2) → ZMod 2,
      ∀ x : V → ZMod 2, (∑ j, msg j (fun i => x i.val)) = ∑ S ∈ terms, ∏ i ∈ S, x i := by
  classical
  have unused (S : ↥terms) : ∃ j, j ∉ S.val.image owner := by
    by_contra! h; have eq : S.val.image owner = univ := eq_univ_of_forall h
    have bound := card_image_le (s := S.val) (f := owner)
    rw [eq,card_univ,Fintype.card_fin] at bound; exact (degrees _ S.property).not_ge bound
  choose sender free using unused
  let msg (j : Fin k) (v : {i : V // owner i ≠ j} → ZMod 2) :=
    ∑ S : ↥terms, if sender S = j then ∏ i ∈ S.val, (if h : owner i ≠ j then v ⟨i,h⟩ else 0) else 0
  refine ⟨msg,?_⟩; intro x; simp only [msg]; rw [sum_comm, ← sum_attach terms]
  apply sum_congr rfl; intro S _
  rw [sum_eq_single (sender S)]
  · simp only [ite_true]; apply prod_congr rfl; intro i hi
    have h : owner i ≠ sender S := fun eq => free S (eq ▸ mem_image_of_mem owner hi)
    simp [h]
  · intro b _ h; simp [h.symm]
  · simp

end MathlibExt.Computability.CommunicationComplexity
