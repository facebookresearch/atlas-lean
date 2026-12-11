/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Randomized
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Classical in
/-- **A zero-rectangle cover for a row-sparse Boolean table.**
Let $X,Y$ be finite input sets. Suppose each row of a Boolean table has at most $t$ true
entries, where $t>0$. If $|X||Y|<2^k$, then at most $2tk$ rectangles cover exactly the
false entries. Each rectangle is the product of a row set and a column set; the cover
requires no sparsity bound on columns. Empty input sets are allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Exercise 2.1, p. 43.
The source assumes regular rows and columns; only the upper bound per row is needed here. -/
theorem row_sparse_zero_cover {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (t k : ℕ) (ht : 0 < t) (h : Fintype.card X * Fintype.card Y < 2 ^ k)
    (row : ∀ x, (univ.filter fun y => f x y = true).card ≤ t) :
    ∃ (A : Fin k → Fin (2*t) → Finset X) (B : Fin k → Fin (2*t) → Finset Y),
      ∀ x y, f x y = false ↔ ∃ i c, x ∈ A i c ∧ y ∈ B i c := by
  classical
  let C := Fin (2*t)
  let H := Y → C
  have cp : 0 < 2*t := by omega
  let _ : Nonempty C := ⟨⟨0,cp⟩⟩
  let good x := univ.filter fun y => f x y = true
  let collide y v := univ.filter fun p : H => p y = p v
  let bad x y := (good x).biUnion (collide y)
  have half x y (hz : f x y=false) : (bad x y).card * 2 ≤ Fintype.card H := by
    have le := Nat.mul_le_mul_right (2*t) (card_biUnion_le (s := good x) (t := collide y))
    rw [sum_mul] at le
    have eq (v) (hv : v ∈ good x) : (collide y v).card * (2*t) = Fintype.card H := by
      have ne : y ≠ v := by rintro rfl; simp [good,hz] at hv
      simpa [C,collide,H] using card_filter_apply_eq_apply_mul (β := C) ne
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul] at le
    have aux := le.trans (Nat.mul_le_mul_right _ (row x))
    exact Nat.le_of_mul_le_mul_right (show (bad x y).card * 2 * t ≤ Fintype.card H * t by
      simpa [bad,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using aux) ht
  let D := (univ : Finset (X × Y)).filter fun p => f p.1 p.2 = false
  let miss (p : X × Y) := Fintype.piFinset (fun _ : Fin k => bad p.1 p.2)
  have bd : (D.biUnion miss).card * 2^k ≤ D.card * (Fintype.card H)^k := calc
    _ ≤ (∑ p ∈ D, (miss p).card) * 2^k := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ p ∈ D, (miss p).card * 2^k := sum_mul ..
    _ ≤ ∑ _p ∈ D, (Fintype.card H)^k := sum_le_sum fun p hp => by
      simpa [miss,mul_pow] using Nat.pow_le_pow_left (half p.1 p.2 (mem_filter.mp hp).2) k
    _ = _ := by simp
  have smaller : (D.biUnion miss).card < Fintype.card (Fin k → H) := by
    have d : D.card < 2^k := (card_filter_le ..).trans_lt (by simpa [Fintype.card_prod] using h)
    have strict := bd.trans_lt (Nat.mul_lt_mul_of_pos_right d (pow_pos Fintype.card_pos k))
    rw [Nat.mul_comm (2^k)] at strict; simpa using Nat.lt_of_mul_lt_mul_right strict
  obtain ⟨hash,_,outside⟩ := exists_mem_notMem_of_card_lt_card (smaller.trans_eq card_univ.symm)
  refine ⟨fun i c => univ.filter fun x => ∀ v ∈ good x, hash i v ≠ c,
    fun i c => univ.filter fun y => hash i y=c,?_⟩
  intro x y; constructor
  · intro zero
    have notall : ¬∀ i, hash i ∈ bad x y := fun all => outside (mem_biUnion.mpr
      ⟨(x,y),mem_filter.mpr ⟨mem_univ _,zero⟩,Fintype.mem_piFinset.mpr all⟩)
    obtain ⟨i,sep⟩ := not_forall.mp notall
    exact ⟨i,hash i y,mem_filter.mpr ⟨mem_univ _,fun v hv e => sep (mem_biUnion.mpr
      ⟨v,hv,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩)⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · rintro ⟨i,c,a,b⟩; by_contra! one
    exact (mem_filter.mp a).2 y (mem_filter.mpr ⟨mem_univ _,by simpa using one⟩) (mem_filter.mp b).2

end MathlibExt.Computability.CommunicationComplexity
