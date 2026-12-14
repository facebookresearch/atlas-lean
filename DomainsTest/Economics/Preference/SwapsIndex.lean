/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.SwapsIndex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-!
# Tests for the swaps index

On `Bool`, the collection `coll` chooses `true` from the menu of both alternatives with frequency
`1/2`, and each alternative from its singleton menu with frequency `1/4`. It is monotone for the
preference `first true` that ranks `true` above `false`, and every nonempty menu has positive
frequency, so `first true` is its only swaps preference and `first false` is not one.
-/

namespace DomainsTest.Economics.Preference.SwapsIndex

open MathlibExt.Order MathlibExt.Economics.Preference.SwapsIndex

-- The preference that ranks `b` above `!b`.
def first (b : Bool) : StrictTotalOrder Bool where
  lt x y := x = b ∧ y = !b
  irrefl x h := by cases x <;> cases b <;> simp_all
  trans h1 h2 := ⟨h1.1, h2.2⟩
  total {x y} h := by cases x <;> cases y <;> cases b <;> simp_all

-- The four menus of `Bool`.
private theorem univ_finset_bool :
    (Finset.univ : Finset (Finset Bool)) = {∅, {true}, {false}, {true, false}} := by
  decide

-- Choose `true` from the menu of both alternatives, and each alternative from its singleton.
noncomputable def coll : Collection Bool where
  freq A a := if A = {true, false} then (if a = true then 1 / 2 else 0) else
    if A = {a} then 1 / 4 else 0
  freq_nonneg A a _ := by split_ifs <;> norm_num
  sum_freq := by
    rw [univ_finset_bool]
    have h1 : ({true} : Finset Bool) ≠ {true, false} := by decide
    have h2 : ({false} : Finset Bool) ≠ {true, false} := by decide
    have h3 : ({true, false} : Finset Bool) ≠ {false} := by decide
    have h4 : ({true, false} : Finset Bool) ≠ {true} := by decide
    norm_num [Finset.sum_insert, Finset.sum_pair, h1, h2, h3, h4]
  freq_eq_zero_of_not_mem A a ha := by
    have h1 : A ≠ {true, false} := fun h => ha (by rw [h]; cases a <;> decide)
    have h2 : A ≠ {a} := fun h => ha (by rw [h]; exact Finset.mem_singleton_self a)
    simp only [h1, h2, ↓reduceIte]

-- `{true, false}` is neither singleton.
private theorem pair_ne_true : ({true, false} : Finset Bool) ≠ {true} := by decide

private theorem pair_ne_false : ({true, false} : Finset Bool) ≠ {false} := by decide

-- The only menu that contains both alternatives is the menu of both.
private theorem filter_pair :
    (Finset.univ.filter fun A : Finset Bool => {true, false} ⊆ A) = {{true, false}} := by
  decide

theorem coll_isPMonotone : coll.IsPMonotone (first true) := by
  intro x y hxy
  obtain ⟨rfl, rfl⟩ := hxy
  simp only [Bool.not_true, filter_pair, Finset.sum_singleton]
  norm_num [coll]

-- Every nonempty menu has positive frequency.
theorem coll_pos : ∀ A : Finset Bool, A.Nonempty → 0 < ∑ a ∈ A, coll.freq A a := by
  intro A hA
  have hA' : A ∈ (Finset.univ : Finset (Finset Bool)) := Finset.mem_univ A
  rw [univ_finset_bool] at hA'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA'
  rcases hA' with rfl | rfl | rfl | rfl
  · exact absurd hA Finset.not_nonempty_empty
  · norm_num [coll, pair_ne_true.symm]
  · norm_num [coll, pair_ne_false.symm]
  · norm_num [coll, Finset.sum_pair]

example : coll.IsSwapsPreference (first true) :=
  (Collection.isSwapsPreference_of_isPMonotone coll_isPMonotone).1

example : ¬ coll.IsSwapsPreference (first false) := fun h => by
  have := (Collection.isSwapsPreference_of_isPMonotone coll_isPMonotone).2 coll_pos _ h
  have h1 : (first false).lt false true := ⟨rfl, rfl⟩
  rw [this] at h1
  exact absurd h1.1 (by decide)

end DomainsTest.Economics.Preference.SwapsIndex
