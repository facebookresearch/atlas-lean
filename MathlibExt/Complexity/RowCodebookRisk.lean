/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Classical in
/-- **Optimal encodings and decodings for a one-way Boolean table.**
Let $f$ be a Boolean table on finite row and column sets. Alice sends one symbol from a
nonempty finite alphabet $M$, and Bob predicts from that symbol and his column. With errors
counted over the entire table, a fixed decoder is optimized by assigning each row to a
nearest decoder row in Hamming distance. For a fixed encoder the minimum error equals the
sum, over messages and columns, of the smaller of the two label counts in that cell.
In particular exact prediction is possible if and only if the number of distinct rows is
at most $|M|$. Empty input sets and unoccupied message cells are allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Lemma 2.8 and Theorem 2.9, p. 35; Chapter 3,
average-case error, p. 48.
The finite error characterizations extend exact transmission of the row identity. -/
theorem row_codebook_risk {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    (f : X → Y → Bool) :
    let dist := fun (x : X) (v : Y → Bool) => (univ.filter fun y => f x y ≠ v y).card
    let err := fun (send : X → M) (g : M → Y → Bool) => ∑ x, dist x (g (send x))
    (∀ g, ∃ send, (∀ x i, dist x (g (send x)) ≤ dist x (g i)) ∧
      ∀ other, err send g ≤ err other g) ∧
    (∀ send, let N := fun i y b => (univ.filter fun x => send x=i ∧ f x y=b).card
      ∃ g, err send g = ∑ i, ∑ y, min (N i y true) (N i y false) ∧
        ∀ other, err send g ≤ err send other) ∧
    ((∃ send g, err send g = 0) ↔ (univ.image f).card ≤ Fintype.card M) := by
  classical
  intro dist err
  constructor
  · intro g; choose enc _ least using fun x => exists_min_image univ (fun i : M => dist x (g i))
      univ_nonempty
    exact ⟨enc,fun x i => least x i (mem_univ _),fun other =>
      sum_le_sum fun x _ => least x _ (mem_univ _)⟩
  constructor
  · intro send N
    have count (g : M → Y → Bool) : err send g = ∑ i, ∑ y, N i y (!(g i y)) := by
      have one (x : X) (y : Y) : (if f x y ≠ g (send x) y then 1 else (0:ℕ)) =
          ∑ i : M, if send x=i ∧ f x y= !(g i y) then 1 else 0 := by
        rw [sum_eq_single (send x)]
        · cases f x y <;> cases g (send x) y <;> simp
        · intro j _ ne; simp [Ne.symm ne]
        · simp
      dsimp only [err,dist,N]; simp only [card_filter]; simp_rw [one]
      rw [sum_comm]; conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro y _; rw [sum_comm]
    let g i y := decide (N i y false ≤ N i y true)
    have opt i y : N i y (!(g i y)) = min (N i y true) (N i y false) := by
      by_cases h : N i y false ≤ N i y true <;> simp [g,h,min_def]; omega
    refine ⟨g,by rw [count]; simp_rw [opt],?_⟩
    intro other; rw [count,count]; simp_rw [opt]; apply sum_le_sum; intro i _; apply sum_le_sum
    intro y _; cases other i y <;> simp
  · have perfect send g : err send g = 0 ↔ ∀ x, g (send x) = f x := by
      simp only [err,dist,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,
        true_implies,card_eq_zero,filter_eq_empty_iff,not_not,funext_iff]; simp [eq_comm]
    constructor
    · rintro ⟨send,g,h⟩; have pred := (perfect ..).mp h
      have inc : univ.image f ⊆ univ.image g := by
        intro v hv; obtain ⟨x,_,rfl⟩ := mem_image.mp hv
        exact mem_image.mpr ⟨send x,mem_univ _,pred x⟩
      exact (card_le_card inc).trans (card_image_le.trans_eq card_univ)
    · intro small; let R := univ.image f
      obtain ⟨e⟩ : Nonempty (R ↪ M) := Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_coe]; exact small)
      let g (m : M) := if h : ∃ v : R, e v=m then h.choose.val else fun _ => false
      refine ⟨fun x => e ⟨f x,mem_image_of_mem _ (mem_univ x)⟩,g,(perfect ..).mpr ?_⟩
      intro x; let v : R := ⟨f x,mem_image_of_mem _ (mem_univ x)⟩
      change g (e v) = v.val; dsimp [g]; split
      · rename_i h; exact congrArg Subtype.val (e.injective h.choose_spec)
      · next h => exact (h ⟨v,rfl⟩).elim

end MathlibExt.Computability.CommunicationComplexity
