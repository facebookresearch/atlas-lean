/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Classical in
/-- **Two simultaneous messages for lookup at the sum of cyclic addresses.**
For $n>0$, let $x$ be a cyclic table of $n$ bits. In the three-player forehead model one
sender sees $j,x$, the other sees $i,x$, and the receiver sees $i,j$. The first can send a
word of $\lfloor n/2\rfloor$ bits and the second just one bit, without seeing each other's
messages, so that the receiver always reconstructs $x_{i+j\bmod n}$. This includes odd
and even table lengths and requires no shared random seed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Exercise 4.3, pp. 60–61. -/
theorem cyclic_lookup_messages (n : ℕ) [NeZero n] :
    ∃ (first : ZMod n → (ZMod n → Bool) → Fin (n/2) → Bool)
      (second : ZMod n → (ZMod n → Bool) → Bool)
      (out : ZMod n → ZMod n → (Fin (n/2) → Bool) → Bool → Bool),
      ∀ i j x, out i j (first j x) (second i x) = x (i+j) := by
  classical
  let τ (j a : ZMod n) := j-a
  have inv j a : τ j (τ j a) = a := by simp [τ]
  let L (j : ZMod n) := univ.filter fun a : ZMod n => a.val < (τ j a).val
  have disj j : Disjoint (L j) ((L j).image (τ j)) := by
    rw [disjoint_left]; intro a low high; obtain ⟨b,hb,rfl⟩ := mem_image.mp high
    have l := (mem_filter.mp low).2; rw [inv] at l; exact (lt_asymm l (mem_filter.mp hb).2)
  have sz j : (L j).card ≤ n/2 := by
    have inj : Function.Injective (τ j) := (show Function.Involutive (τ j) from inv j).injective
    have le := card_le_univ (L j ∪ (L j).image (τ j)); rw [card_union_of_disjoint (disj _),
      card_image_of_injective _ inj,ZMod.card] at le; omega
  let enc j (a : L j) : Fin (n/2) := Fin.castLE (sz j) ((L j).equivFin a)
  have inj j : Function.Injective (enc j) := fun _ _ h =>
    (L j).equivFin.injective (Fin.ext (congrArg (fun k : Fin (n/2) => k.val) h))
  let first j (x : ZMod n → Bool) (k : Fin (n/2)) := if h : ∃ a : L j, enc j a=k then
      let t := h.choose.val; xor (x t) (x (τ j t)) else false
  have recover j x (a : L j) : first j x (enc j a) = xor (x a) (x (τ j a)) := by
    dsimp [first]; split
    · rename_i h; rw [inj j h.choose_spec]
    · next h => exact (h ⟨a,rfl⟩).elim
  let out (i j : ZMod n) (w : Fin (n/2) → Bool) (b : Bool) :=
    if h : -i ∈ L j then xor b (w (enc j ⟨-i,h⟩)) else
    if h : i+j ∈ L j then xor b (w (enc j ⟨i+j,h⟩)) else b
  refine ⟨first,fun i x => x (-i),out,?_⟩; intro i j x
  have one : τ j (-i) = i+j := by simp [τ,add_comm]
  have two : τ j (i+j) = -i := by simp [τ]
  dsimp only [out]; split
  · rename_i h; rw [recover j x ⟨-i,h⟩]
    change xor _ (xor _ (x (τ j (-i)))) = _
    rw [one]; cases x (-i) <;> cases x (i+j) <;> rfl
  · rename_i h; split
    · rename_i yes; rw [recover j x ⟨i+j,yes⟩]
      change xor _ (xor _ (x (τ j (i+j)))) = _
      rw [two]; cases x (-i) <;> cases x (i+j) <;> rfl
    · rename_i h'; have eq : (-i).val=(i+j).val := by
        simp [L,one,two] at h h'; omega
      exact congrArg x (ZMod.val_injective n eq)

end MathlibExt.Computability.CommunicationComplexity
