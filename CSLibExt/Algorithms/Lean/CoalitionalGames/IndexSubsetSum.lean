/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

@[expose] public section

/-!
# The other voters' weights

A binary weighted voting input is a list `w = (w₀, …, w_{n-1})` of natural numbers; player `j` of
`Fin n` has weight `w.get j`. The subset-sum procedures of CSLib speak about sublists of a list of
numbers, the voting theorems about coalitions of players. `otherWeights w i` lists the weights of
every player except `i`; it is `w.eraseIdx i` (`otherWeights_eq_eraseIdx`), and its sublist sums
are exactly the total weights of the coalitions without `i` (`exists_sublist_otherWeights_iff`).
The list facts behind both are the generic `List.map_get_filter_ne_finRange` and
`List.exists_sublist_eraseIdx_sum_eq_iff`.
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset

/-- **The other players' weights.** The weights of every player except `i`, in index order. -/
def otherWeights (w : List ℕ) (i : Fin w.length) : List ℕ :=
  ((List.finRange w.length).filter (· ≠ i)).map w.get

/-- **The other weights are the list with entry `i` erased.** -/
theorem otherWeights_eq_eraseIdx (w : List ℕ) (i : Fin w.length) :
    otherWeights w i = w.eraseIdx i :=
  List.map_get_filter_ne_finRange w i

/-- **Sublist sums of the other weights are coalition weights without `i`.** -/
theorem exists_sublist_otherWeights_iff (w : List ℕ) (i : Fin w.length) (z : ℕ) :
    (∃ ys : List ℕ, ys.Sublist (otherWeights w i) ∧ ys.sum = z) ↔
      ∃ S : Finset (Fin w.length), i ∉ S ∧ ∑ j ∈ S, w.get j = z := by
  rw [otherWeights_eq_eraseIdx, List.exists_sublist_eraseIdx_sum_eq_iff]
  rfl

theorem otherWeights_sublist (w : List ℕ) (i : Fin w.length) : (otherWeights w i).Sublist w := by
  rw [otherWeights_eq_eraseIdx]
  exact List.eraseIdx_sublist w i

theorem sum_otherWeights_le (w : List ℕ) (i : Fin w.length) : (otherWeights w i).sum ≤ w.sum :=
  (otherWeights_sublist w i).sum_le_sum fun _ _ => Nat.zero_le _

theorem length_otherWeights_le (w : List ℕ) (i : Fin w.length) :
    (otherWeights w i).length ≤ w.length :=
  (otherWeights_sublist w i).length_le

end Cslib.Algorithms.Lean.CoalitionalGames
