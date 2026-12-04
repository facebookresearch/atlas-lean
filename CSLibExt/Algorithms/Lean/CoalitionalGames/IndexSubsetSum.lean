/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Nat

@[expose] public section

/-!
# Sublist sums of a weight list are coalition sums

A binary weighted voting input is a list `w = (w₀, …, w_{n-1})` of natural numbers; player `j` of
`Fin n` has weight `w.get j`. The subset-sum procedures of CSLib speak about sublists of a list of
numbers, the voting theorems about coalitions of players. This file connects the two: the sums of
the sublists of the other players' weights `otherWeights w i` are exactly the total weights of the
coalitions without `i` (`exists_sublist_otherWeights_iff`).
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset

/-- **The other players' weights.** The weights of every player except `i`, in index order. -/
def otherWeights (w : List ℕ) (i : Fin w.length) : List ℕ :=
  ((List.finRange w.length).filter (· ≠ i)).map w.get

/-- **Sublist sums of a mapped duplicate-free list.** For a duplicate-free list `L` of indices,
the sums of sublists of `L.map f` are exactly the sums of `f` over sets of entries of `L`. -/
theorem exists_sublist_map_iff {ι : Type*} (L : List ι) (hL : L.Nodup)
    (f : ι → ℕ) (z : ℕ) :
    (∃ ys : List ℕ, ys.Sublist (L.map f) ∧ ys.sum = z) ↔
      ∃ S : Finset ι, (∀ j ∈ S, j ∈ L) ∧ ∑ j ∈ S, f j = z := by
  classical
  constructor
  · rintro ⟨ys, hys, rfl⟩
    obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.1 hys
    refine ⟨l'.toFinset, fun j hj => hl'.subset (List.mem_toFinset.1 hj), ?_⟩
    exact List.sum_toFinset f (hL.sublist hl')
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(L.filter (· ∈ S)).map f, List.filter_sublist.map f, ?_⟩
    have hto : (L.filter (· ∈ S)).toFinset = S := by
      ext j
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hS j h, h⟩⟩
    rw [← List.sum_toFinset f (hL.filter _), hto]

/-- **Sublist sums of the other weights are coalition weights without `i`.** -/
theorem exists_sublist_otherWeights_iff (w : List ℕ) (i : Fin w.length) (z : ℕ) :
    (∃ ys : List ℕ, ys.Sublist (otherWeights w i) ∧ ys.sum = z) ↔
      ∃ S : Finset (Fin w.length), i ∉ S ∧ ∑ j ∈ S, w.get j = z := by
  rw [otherWeights, exists_sublist_map_iff _ ((List.nodup_finRange _).filter _)]
  refine exists_congr fun S => and_congr_left fun _ => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun h hi => h i hi rfl, fun h j hj hji => h (hji ▸ hj)⟩

theorem map_get_finRange (w : List ℕ) : (List.finRange w.length).map w.get = w := by
  rw [← List.ofFn_eq_map, List.ofFn_get]

/-- **The total weight of all players is the sum of the list.** -/
theorem sum_univ_get (w : List ℕ) : ∑ j : Fin w.length, w.get j = w.sum := by
  rw [← List.sum_ofFn, List.ofFn_get]

/-- **A coalition weighs at most the total weight.** -/
theorem sum_le_sum_list (w : List ℕ) (S : Finset (Fin w.length)) :
    ∑ j ∈ S, w.get j ≤ w.sum := by
  rw [← sum_univ_get]
  exact sum_le_sum_of_subset (subset_univ S)

theorem otherWeights_sublist (w : List ℕ) (i : Fin w.length) : (otherWeights w i).Sublist w := by
  conv_rhs => rw [← map_get_finRange w]
  exact List.filter_sublist.map _

theorem sum_otherWeights_le (w : List ℕ) (i : Fin w.length) : (otherWeights w i).sum ≤ w.sum :=
  (otherWeights_sublist w i).sum_le_sum fun _ _ => Nat.zero_le _

theorem length_otherWeights_le (w : List ℕ) (i : Fin w.length) :
    (otherWeights w i).length ≤ w.length :=
  (otherWeights_sublist w i).length_le

/-- **The other weights are the list with entry `i` erased.** -/
theorem otherWeights_eq_eraseIdx (w : List ℕ) (i : Fin w.length) :
    otherWeights w i = w.eraseIdx i := by
  induction w with
  | nil => exact i.elim0
  | cons a w ih =>
    have hmap : ((a :: w).get ∘ Fin.succ) = w.get := by
      funext k
      simp
    refine Fin.cases ?_ (fun i' => ?_) i
    · change ((List.finRange (w.length + 1)).filter (· ≠ 0)).map (a :: w).get = _
      rw [List.finRange_succ, List.filter_cons_of_neg (by simp), List.filter_eq_self.2
        (by simp), List.map_map, hmap, map_get_finRange]
      rfl
    · change ((List.finRange (w.length + 1)).filter (· ≠ i'.succ)).map (a :: w).get = _
      rw [List.finRange_succ, List.filter_cons_of_pos (by simp [(Fin.succ_ne_zero i').symm]),
        List.filter_map, List.map_cons, List.map_map]
      have hp : ((fun j => decide (j ≠ i'.succ)) ∘ Fin.succ) = fun j => decide (j ≠ i') := by
        funext j
        simp
      rw [hp, hmap]
      have := ih i'
      simp only [otherWeights] at this
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.eraseIdx_cons_succ, this]

end Cslib.Algorithms.Lean.CoalitionalGames
