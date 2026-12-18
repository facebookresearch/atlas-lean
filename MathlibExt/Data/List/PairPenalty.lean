/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card

/-!
# Pair penalties of a linear arrangement

An asymmetric penalty is charged once for each pair, oriented from the earlier to the
later entry. Appending a final entry pays only for pairs ending there. On a list without
repetitions this charge depends on the set of preceding entries, not their order.
-/

@[expose] public section
namespace List.PairPenalty
variable {α : Type*}

/-- **Total directed pair penalty in list order.** `total p [a₀, …, aₙ₋₁]` is the sum of
`p aᵢ aⱼ` over positions `i < j`, with the earlier entry first and repeated entries counted
by position: `total p [] = 0` and `total p (x :: xs) = (xs.map (p x)).sum + total p xs`.

Source: oriented-pair objective defined here. -/
def total (p : α → α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => (xs.map (p x)).sum + total p xs

/-- **Appending one entry creates exactly its incoming pairs.** The formula also holds
on lists with repeated entries, counting positions with multiplicity.

Source: splitting oriented list pairs by the last endpoint, proved here. -/
theorem snoc (p : α → α → ℕ) (xs : List α) (a : α) :
    total p (xs ++ [a]) = total p xs + (xs.map (fun x => p x a)).sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih]; omega

/-- **Set-based marginal cost of a last entry.** For a permutation prefix, the sum over
its positions equals the sum over its finite set of labels.

Source: the last-endpoint identity and the nodup list/finite-set sum correspondence. -/
theorem snoc_set [DecidableEq α] (p : α → α → ℕ) {xs : List α} (nd : xs.Nodup) (a : α) :
    total p (xs ++ [a]) = total p xs + ∑ x ∈ xs.toFinset, p x a := by
  rw [snoc]; congr 1
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd
    simp [Finset.sum_insert, fresh, ih sub]

private theorem sum_plus {γ : Type*} (L : List γ) (f g : γ → ℕ) :
    (L.map (fun i => f i + g i)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem plus (p q : α → α → ℕ) (xs : List α) :
    total (fun i j => p i j + q i j) xs = total p xs + total q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih,sum_plus]; omega

/-- **Pair objective is additive over a list of penalty matrices**, even if individual
matrices repeat. This permits summing voters first, then optimizing a single matrix.

Source: finite sum interchange for ordered pairs, proved here. -/
theorem total_sum {β : Type*} (f : β → α → α → ℕ) (vs : List β) (xs : List α) :
    total (fun i j => (vs.map (fun v => f v i j)).sum) xs =
      (vs.map (fun v => total (f v) xs)).sum := by
  induction vs with
  | nil =>
    change total (fun _ _ => 0) xs = 0
    induction xs with | nil => rfl | cons x xs ih => simp [total,ih]
  | cons v vs ih => simp only [List.map_cons,List.sum_cons,plus,ih]

end List.PairPenalty
