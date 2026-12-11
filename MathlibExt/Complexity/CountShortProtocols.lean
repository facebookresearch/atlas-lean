/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

open Classical in
/-- **Few Boolean tables admit short deterministic communication.**
For finite input sets $X,Y$ and any bit budget $d$, the number of Boolean tables on
$X\times Y$ computable by deterministic binary protocols of depth at most $d$ is at most
$2^{(|X|+|Y|)2^d}$. In particular the fraction of such tables is at most this number
divided by $2^{|X||Y|}$. Empty input sets are permitted.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Lemmas 1.5–1.6, pp. 18–19, and Exercise 1.5, p. 30.
The rectangle argument gives an explicit finite count for the exercise. -/
theorem short_protocol_count (X Y : Type*) [Fintype X] [Fintype Y] (d : ℕ) :
    let easy := univ.filter fun f : X → Y → Bool => ∃ P : Protocol X Y, P.Computes f ∧ P.depth ≤ d
    easy.card ≤ 2^((Fintype.card X + Fintype.card Y)*2^d) := by
  classical
  intro easy
  let B := Fin (2^d) → (Finset X × Finset Y)
  let table (b : B) (x : X) (y : Y) := decide (∃ i, x ∈ (b i).1 ∧ y ∈ (b i).2)
  have cover : easy ⊆ univ.image table := by
    intro f hf
    obtain ⟨P,correct,short⟩ := (mem_filter.mp hf).2
    obtain ⟨idx⟩ : Nonempty (P.leaves ↪ Fin (2^d)) := Function.Embedding.nonempty_of_card_le
      (by simpa using P.card_leaves_le.trans (Nat.pow_le_pow_right (by decide) short))
    let row (i : Fin (2^d)) := univ.filter fun x : X => ∃ y,
      idx ⟨P.transcript x y,P.transcript_mem_leaves x y⟩ = i ∧ P.eval x y = true
    let col (i : Fin (2^d)) := univ.filter fun y : Y => ∃ x,
      idx ⟨P.transcript x y,P.transcript_mem_leaves x y⟩ = i
    refine mem_image.mpr ⟨fun i => (row i,col i),mem_univ _,?_⟩
    funext x y; apply Bool.eq_iff_iff.mpr
    change decide (∃ i, x ∈ row i ∧ y ∈ col i) = true ↔ f x y = true
    rw [decide_eq_true_eq, ← correct x y]; constructor
    · rintro ⟨i,hx,hy⟩; obtain ⟨v,hv,one⟩ := (mem_filter.mp hx).2
      obtain ⟨u,hu⟩ := (mem_filter.mp hy).2
      have paths := congrArg Subtype.val (idx.injective (hv.trans hu.symm))
      exact (P.eval_eq_of_transcript_eq (P.transcript_cross paths)).trans one
    · intro yes; exact ⟨_,mem_filter.mpr ⟨mem_univ _,y,rfl,yes⟩,
        mem_filter.mpr ⟨mem_univ _,x,rfl⟩⟩
  calc easy.card ≤ (univ.image table).card := card_le_card cover
       _ ≤ Fintype.card B := card_image_le.trans_eq card_univ
       _ = _ := by simp [B,Fintype.card_prod, ← pow_add, ← pow_mul]

end MathlibExt.Computability.CommunicationComplexity
