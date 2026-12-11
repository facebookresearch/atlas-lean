/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol Matrix

private lemma alternating {r : ℕ} (D : Finset (Fin r)) :
    (∑ s ∈ D.powerset, (-1:ℝ)^s.card) = if D=∅ then 1 else 0 := by
  have e := prod_one_add (f := fun _ : Fin r => (-1:ℝ)) D
  by_cases h : D = ∅
  · simp [h]
  · simpa [h,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)] using e.symm

open Classical in
/-- **Rank from a rectangle cover of bounded overlap.**
Let the true entries of a Boolean table on finite column inputs and arbitrary row inputs
be exactly the union of $r$ rectangles. Suppose no input belongs to more than $t$ of them.
Its real zero-one matrix has rank at most the number of nonempty subsets of $[r]$ of size
at most $t$. In particular an unambiguous cover costs at most one rank dimension per
rectangle, while overlap two allows the singleton and pair intersections. There is no
requirement to cover the false entries.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Definition 1.27, p. 27; Chapter 2, Fact 2.1 and Lemma
2.10, pp. 33 and 35.
The bounded-overlap estimate extends the source's rank calculation for disjoint rectangles. -/
theorem bounded_overlap_cover_rank {X Y : Type*} [Fintype Y] {r t : ℕ}
    (f : X → Y → Bool) (A : Fin r → Set X) (B : Fin r → Set Y)
    (cover : ∀ x y, f x y = true ↔ ∃ i, x ∈ A i ∧ y ∈ B i)
    (limit : ∀ x y, (univ.filter fun i => x ∈ A i ∧ y ∈ B i).card ≤ t) :
    (commMatrix ℝ f).rank ≤
      (univ.filter fun J : Finset (Fin r) => J.Nonempty ∧ J.card ≤ t).card := by
  classical
  let H := univ.filter fun J : Finset (Fin r) => J.Nonempty ∧ J.card ≤ t
  let U : Matrix X H ℝ := fun x J => if ∀ j ∈ J.val, x ∈ A j then -((-1:ℝ)^J.val.card) else 0
  let V : Matrix H Y ℝ := fun J y => if ∀ j ∈ J.val, y ∈ B j then 1 else 0
  have eq : commMatrix ℝ f = U*V := by
    ext x y; let D := univ.filter fun i => x ∈ A i ∧ y ∈ B i
    have entry (J : H) : U x J*V J y = if J.val ⊆ D then -((-1:ℝ)^J.val.card) else 0 := by
      have iff : J.val ⊆ D ↔ (∀ j ∈ J.val, x ∈ A j) ∧ ∀ j ∈ J.val, y ∈ B j := by
        simp [D,subset_iff,forall_and]
      dsimp [U,V]; split_ifs <;> simp_all
    have inside : H.filter (· ⊆ D) = D.powerset.erase ∅ := by
      ext J; simp only [H,mem_filter,mem_univ,true_and,mem_erase,mem_powerset]
      constructor
      · rintro ⟨⟨someJ,_⟩,sub⟩; exact ⟨someJ.ne_empty,sub⟩
      · rintro ⟨ne,sub⟩
        exact ⟨⟨nonempty_iff_ne_empty.mpr ne,(card_le_card sub).trans (limit x y)⟩,sub⟩
    have leaf : (∑ J : H, (if J.val ⊆ D then -((-1:ℝ)^J.val.card) else 0)) =
        -(∑ J ∈ D.powerset.erase ∅, (-1:ℝ)^J.card) := by
      rw [sum_coe_sort H (fun J => if J ⊆ D then -((-1:ℝ)^J.card) else 0), ← sum_filter,
        inside,sum_neg_distrib]
    have tot := alternating D
    rw [← add_sum_erase D.powerset (fun J => (-1:ℝ)^J.card) (by simp : ∅ ∈ D.powerset)] at tot
    have existsD : D.Nonempty ↔ f x y = true := by simp [D,Finset.Nonempty,cover]
    rw [Matrix.mul_apply]; simp_rw [entry]; rw [leaf]; change (if f x y then (1:ℝ) else 0) = _
    by_cases e : D=∅
    · have no : f x y ≠ true := fun hit => (existsD.mpr hit).ne_empty e; simp [e,no]
    · have yes := existsD.mp (nonempty_iff_ne_empty.mpr e); simp [yes]; simp [e] at tot; linarith
  rw [eq]; exact (rank_mul_le_left U V).trans (U.rank_le_card_width.trans_eq (Fintype.card_coe H))

end MathlibExt.Computability.CommunicationComplexity
