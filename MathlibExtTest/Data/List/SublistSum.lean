/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.SublistSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.Order.Group.Nat

/-! Importing clients of the sublist-sum lemmas, with positive and negative instances. -/

open Finset

namespace MathlibExtTest.Data.List.SublistSum

#check @List.exists_sublist_map_sum_eq_iff
#check @List.map_get_filter_ne_finRange
#check @List.exists_sublist_eraseIdx_sum_eq_iff
#check @List.sum_getElem_le_sum

/-- Erasing position `1` of `[3, 5, 7]` leaves `[3, 7]`, as the filtered positions list it. -/
example : (([3, 5, 7] : List ℕ).eraseIdx 1) = [3, 7] := by decide

example : ((List.finRange 3).filter (· ≠ (1 : Fin 3))).map ([3, 5, 7] : List ℕ).get = [3, 7] :=
  List.map_get_filter_ne_finRange [3, 5, 7] 1

/-- `10` is a sublist sum of `[3, 5, 7].eraseIdx 1 = [3, 7]`: the positions `{0, 2}`. -/
example : ∃ S : Finset (Fin 3), (1 : Fin 3) ∉ S ∧ ∑ j ∈ S, ([3, 5, 7] : List ℕ)[j] = 10 :=
  (List.exists_sublist_eraseIdx_sum_eq_iff [3, 5, 7] 1 10).1 ⟨[3, 7], by decide, by decide⟩

/-- `8` is not: every set of positions avoiding `1` sums to `0`, `3`, `7` or `10`. -/
example : ¬ ∃ ys : List ℕ, ys.Sublist (([3, 5, 7] : List ℕ).eraseIdx 1) ∧ ys.sum = 8 := by
  rintro ⟨ys, hys, hsum⟩
  have : ∀ zs ∈ ([3, 7] : List ℕ).sublists, zs.sum ≠ 8 := by decide
  exact this ys (List.mem_sublists.2 (by simpa using hys)) hsum

/-- The duplicate-free hypothesis matters: `[0, 0].map id` has the sublist `[0, 0]` with sum `0`,
and so does the empty set, but a sum of `2` from repeated index `1` needs two copies. -/
example : ∃ ys : List ℕ, ys.Sublist (([1, 1] : List ℕ).map id) ∧ ys.sum = 2 :=
  ⟨[1, 1], by simp, rfl⟩

example : ¬ ∃ S : Finset ℕ, (∀ j ∈ S, j ∈ ([1, 1] : List ℕ)) ∧ ∑ j ∈ S, id j = 2 := by
  rintro ⟨S, hS, hsum⟩
  have hsub : S ⊆ {1} := fun j hj => by simpa using hS j hj
  rcases Finset.subset_singleton_iff.1 hsub with rfl | rfl <;> simp at hsum

/-- Any set of positions of `[3, 5, 7]` sums to at most `15`. -/
example (S : Finset (Fin 3)) : ∑ j ∈ S, ([3, 5, 7] : List ℕ)[j] ≤ 15 :=
  List.sum_getElem_le_sum [3, 5, 7] S

end MathlibExtTest.Data.List.SublistSum
