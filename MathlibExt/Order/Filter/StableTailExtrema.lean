/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic

/-!
# Unattained suprema of sequence tails

Passing to the next tail deletes a single value. If the tail supremum is not attained,
that deletion cannot decrease it. The same observation in the extended real line covers
unbounded tails of a real sequence.
-/

public section

open Set

namespace Filter

private lemma image_nat_tail_step {α : Type*} (x : ℕ → α) (n : ℕ) :
    x '' Ici n = insert (x n) (x '' Ici (n + 1)) := by
  ext y
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_or_lt_of_le hk with rfl | h
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨k, h, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨n, by simp, rfl⟩
    · exact ⟨k, le_trans (Nat.le_succ n) hk, rfl⟩

/-- **Persistence of an unattained tail supremum.** Let $(x_n)_{n\ge0}$ be a sequence in a
conditionally complete linear order, with range bounded below and above. Write
$A_j=\{x_k:k\ge j\}$. If $\sup A_l$ does not belong to $A_l$ at some index $l$, then
$\sup A_j=\sup A_l$ for every $j\ge l$, and the limit superior of the sequence is $\sup A_l$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.16, p. 82, https://www.jirka.org/ra/. The exercise is for bounded real
sequences; the formulation for conditionally complete linear orders is derived here. -/
theorem tail_sSup_and_limsup_eq_of_notMem {α : Type*} [ConditionallyCompleteLinearOrder α]
    (x : ℕ → α) (lo : BddBelow (range x)) (hi : BddAbove (range x)) (l : ℕ)
    (hn : sSup (x '' Ici l) ∉ x '' Ici l) :
    (∀ j ≥ l, sSup (x '' Ici j) = sSup (x '' Ici l)) ∧ limsup x atTop = sSup (x '' Ici l) := by
  have ne (k : ℕ) : (x '' Ici k).Nonempty := ⟨x k, k, by simp, rfl⟩
  have hb (k : ℕ) : BddAbove (x '' Ici k) := hi.mono (image_subset_range _ _)
  have hsup (k : ℕ) (hk : l ≤ k) : sSup (x '' Ici k) = sSup (x '' Ici l) := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ n hln ih =>
      have hv : x n < sSup (x '' Ici l) := lt_of_le_of_ne (le_csSup (hb l) ⟨n, hln, rfl⟩)
        (fun he ↦ hn ⟨n, hln, he⟩)
      have heq : sSup (x '' Ici l) = max (x n) (sSup (x '' Ici (n + 1))) := by
        conv_lhs => rw [← ih, image_nat_tail_step x n, csSup_insert (hb _) (ne _)]
      have hnext : x n < sSup (x '' Ici (n + 1)) := by
        by_contra! hle
        exact hv.ne (heq.trans (max_eq_left hle)).symm
      exact (heq.trans (max_eq_right_of_lt hnext)).symm
  refine ⟨hsup, le_antisymm ?_ ?_⟩
  · apply limsup_le_of_le lo.isBoundedUnder_of_range.isCoboundedUnder_le
    exact eventually_atTop.mpr ⟨l, fun k hk ↦ le_csSup (hb l) ⟨k, hk, rfl⟩⟩
  · apply (le_limsup_iff lo.isBoundedUnder_of_range.isCoboundedUnder_le
      hi.isBoundedUnder_of_range).mpr
    intro b hbl
    refine frequently_atTop.mpr fun m ↦ ?_
    have ht : b < sSup (x '' Ici (max l m)) := by rwa [hsup _ (le_max_left l m)]
    obtain ⟨_, ⟨k, hk, rfl⟩, hbk⟩ := exists_lt_of_lt_csSup (ne (max l m)) ht
    exact ⟨k, (le_max_right l m).trans hk, hbk⟩

private theorem stable_top_of_finite_terms {α : Type*} [CompleteLinearOrder α] (x : ℕ → α)
    (hfin : ∀ n, x n ≠ ⊤) (l : ℕ) (h : sSup (x '' Ici l) = ⊤) :
    (∀ j, sSup (x '' Ici j) = ⊤) ∧ limsup x atTop = ⊤ := by
  have hn : sSup (x '' Ici l) ∉ x '' Ici l := by
    rw [h]
    rintro ⟨k, _, hk⟩
    exact hfin k hk
  obtain ⟨ht, hL⟩ := tail_sSup_and_limsup_eq_of_notMem x (OrderBot.bddBelow _)
    (OrderTop.bddAbove _) l hn
  refine ⟨fun j ↦ ?_, hL.trans h⟩
  rcases le_total l j with hj | hj
  · exact (ht j hj).trans h
  · exact top_unique (h ▸ sSup_le_sSup (image_mono (Ici_subset_Ici.mpr hj)) : ⊤ ≤ sSup (x '' Ici j))

/-- **A positive-infinite upper tail bound.** Let $(x_n)_{n\ge0}$ be a real sequence, taking
suprema and the limit superior in the extended real line. If the supremum of $\{x_k:k\ge l\}$
is $+\infty$ for one index $l$, then the supremum of every tail is $+\infty$ and
$\limsup_n x_n=+\infty$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.17(a), p. 82, https://www.jirka.org/ra/. The exercise asks for the limit
superior; the assertion about every tail is derived here. -/
theorem real_tail_sSup_and_limsup_eq_top (x : ℕ → ℝ) (l : ℕ)
    (h : sSup ((fun n ↦ (x n : EReal)) '' Ici l) = ⊤) :
    (∀ j, sSup ((fun n ↦ (x n : EReal)) '' Ici j) = ⊤) ∧
      limsup (fun n ↦ (x n : EReal)) atTop = ⊤ :=
  stable_top_of_finite_terms (fun n ↦ (x n : EReal)) (fun n ↦ EReal.coe_ne_top (x n)) l h

/-- **A negative-infinite lower tail bound.** Let $(x_n)_{n\ge0}$ be a real sequence, taking
infima and the limit inferior in the extended real line. If the infimum of $\{x_k:k\ge l\}$
is $-\infty$ for one index $l$, then the infimum of every tail is $-\infty$ and
$\liminf_n x_n=-\infty$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.17(b), p. 82, https://www.jirka.org/ra/. The exercise asks for the limit
inferior; the assertion about every tail is derived here. -/
theorem real_tail_sInf_and_liminf_eq_bot (x : ℕ → ℝ) (l : ℕ)
    (h : sInf ((fun n ↦ (x n : EReal)) '' Ici l) = ⊥) :
    (∀ j, sInf ((fun n ↦ (x n : EReal)) '' Ici j) = ⊥) ∧
      liminf (fun n ↦ (x n : EReal)) atTop = ⊥ :=
  stable_top_of_finite_terms (α := ERealᵒᵈ) (fun n ↦ OrderDual.toDual (x n : EReal))
    (fun n ↦ EReal.coe_ne_bot (x n)) l h

end Filter
