/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Common padding of two empirical timing laws.**
Given sorted lists of original completion times for two equally weighted groups of records,
match observations by rank and release each pair at its later time. The public release law is
then the same in both groups. At every deadline its late count is exactly the larger of the two
original late counts. Every other matching and common delay-only release has at least as many
late records at each deadline. For a fixed matching, release at the earliest permitted times
attains the optimal deadline count exactly when the two sets of late records are nested.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Definition 10.1, p. 198 (stochastic dominance).
Proved here: the rank-matched common release and the equality condition for a matching.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem common_padding_quantiles {n : ℕ} (x y : Fin n → ℕ) (hx : Monotone x)
    (hy : Monotone y) :
    let late := fun (v : Fin n → ℕ) t => univ.filter (fun i => t<v i)
    let out := fun (e : Equiv.Perm (Fin n)) i => max (x i) (y (e i))
    ∀ t : ℕ, let m := max (late x t).card (late y t).card
      (late (out (Equiv.refl _)) t).card=m ∧
      (∀ e : Equiv.Perm (Fin n),∀ z : Fin n → ℕ,(∀ i,x i≤z i ∧ y (e i)≤z i) →
        m≤(late z t).card) ∧ ∀ e : Equiv.Perm (Fin n),
        (late (out e) t).card=m ↔ late x t ⊆ late (y ∘ e) t ∨ late (y ∘ e) t ⊆ late x t := by
  classical
  intro late out t m
  have perm (e : Equiv.Perm (Fin n)) : (late (y ∘ e) t).card=(late y t).card := by
    have im : (late (y ∘ e) t).map e.toEmbedding=late y t := by
      ext i; simp only [late,mem_filter,mem_univ,true_and,mem_map,Function.comp_apply]
      constructor
      · rintro ⟨j,h,rfl⟩; exact h
      · intro h; exact ⟨e.symm i,by simpa using h,by simp⟩
    rw [←im,card_map]
  have union (e : Equiv.Perm (Fin n)) : late (out e) t=late x t ∪ late (y ∘ e) t := by
    ext i; simp [late,out,lt_max_iff]
  have equality (A B : Finset (Fin n)) : (A ∪ B).card=max A.card B.card ↔ A⊆B ∨ B⊆A := by
    constructor
    · intro h; rcases le_total A.card B.card with less|less
      · left; rw [max_eq_right less] at h
        have equal := eq_of_subset_of_card_le (show B ⊆ A ∪ B from subset_union_right) h.le
        rw [equal]; exact subset_union_left
      · right; rw [max_eq_left less] at h
        have equal := eq_of_subset_of_card_le (show A ⊆ A ∪ B from subset_union_left) h.le
        rw [equal]; exact subset_union_right
    · rintro (h|h)
      · rw [union_eq_right.mpr h,max_eq_right (card_le_card h)]
      · rw [union_eq_left.mpr h,max_eq_left (card_le_card h)]
  have iff (e : Equiv.Perm (Fin n)) : (late (out e) t).card=m ↔
      late x t ⊆ late (y ∘ e) t ∨ late (y ∘ e) t ⊆ late x t := by
    dsimp only [m]; rw [union,←perm e]; exact equality _ _
  refine ⟨(iff _).mpr ?_,?_,iff⟩
  · change late x t ⊆ late y t ∨ late y t ⊆ late x t
    by_contra! bad; obtain ⟨i,xi,yi⟩ := not_subset.mp bad.1
    obtain ⟨j,yj,xj⟩ := not_subset.mp bad.2
    simp only [late,mem_filter,mem_univ,true_and,not_lt] at xi yi yj xj
    rcases le_total i j with h|h
    · exact (xi.trans_le (hx h)).not_ge xj
    · exact (yj.trans_le (hy h)).not_ge yi
  · intro e z h; dsimp only [m]; rw [←perm e]; apply max_le
    · apply card_le_card; intro i hi; simpa [late] using
        (lt_of_lt_of_le (show t<x i by simpa [late] using hi) (h i).1)
    · apply card_le_card; intro i hi; simpa [late] using
        (lt_of_lt_of_le (show t<y (e i) by simpa [late] using hi) (h i).2)

end InformationTheory
