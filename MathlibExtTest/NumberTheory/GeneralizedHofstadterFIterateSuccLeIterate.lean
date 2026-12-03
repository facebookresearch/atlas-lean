/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion
import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterFIterateSuccLeIterate

open MetaMathlibExt

private theorem lookup_value {k n : ℕ} {values : List ℕ} (hn : n < 11)
    (h : (List.range 11).map (hofstadterF k) = values) :
    some (hofstadterF k n) = values[n]? := by
  simpa only [List.getElem?_map, List.getElem?_range hn, Option.map_some] using
    congrArg (fun l : List ℕ => l[n]?) h

-- At k = 2, j = 1 and n = 4 the shifted inequality is strict.
example : (hofstadterF 3)^[2] 4 < (hofstadterF 2)^[1] 4 := by
  have h₂ : hofstadterF 2 4 = 3 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.1)
  have h₃₄ : hofstadterF 3 4 = 3 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.2)
  have h₃₃ : hofstadterF 3 3 = 2 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.2)
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h₃₄, h₃₃, h₂]
  decide

-- At the smallest parameter and j = k, both iterates take the value 1 at n = 2.
example : (hofstadterF 2)^[2] 2 = 1 ∧ (hofstadterF 1)^[1] 2 = 1 := by
  have h₂₂ : hofstadterF 2 2 = 1 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.1)
  have h₂₁ : hofstadterF 2 1 = 1 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.1)
  have h₁₁ : hofstadterF 1 1 = 1 := by
    rw [hofstadterF_eq 1 (by decide : 1 ≤ 1), Function.iterate_one, Nat.sub_self,
      hofstadterF_zero, Nat.sub_zero]
  have h₁₂ : hofstadterF 1 2 = 1 := calc
    _ = 2 - hofstadterF 1 1 := by
      rw [hofstadterF_eq 1 (by decide : 1 ≤ 2), Function.iterate_one]
    _ = 1 := by rw [h₁₁]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h₂₂, h₂₁, h₁₂, and_self]

example : (hofstadterF 3)^[2] 4 ≤ (hofstadterF 2)^[1] 4 :=
  hofstadterF_iterate_succ_le_iterate (k := 2) (j := 1) (by decide) (by decide) 4

-- The letter 2 has increments 1 then 0; the following top letter still increments at depth 2.
example : hofWord 3 2 = 2 ∧
    (hofstadterF 3)^[1] 3 = (hofstadterF 3)^[1] 2 + 1 ∧
    (hofstadterF 3)^[2] 3 = (hofstadterF 3)^[2] 2 ∧
    hofWord 3 3 = 3 ∧ (hofstadterF 3)^[2] 4 = (hofstadterF 3)^[2] 3 + 1 := by
  have hw : hofWord 3 2 = 2 ∧ hofWord 3 3 = 3 := by
    have h := congrArg (fun l : List ℕ => (l[2]?, l[3]?)) hofWord_small_values.2.1
    simp only [List.getElem?_map, List.getElem?_range (by decide : 2 < 8),
      List.getElem?_range (by decide : 3 < 8), Option.map_some, Prod.mk.injEq] at h
    exact ⟨Option.some.inj h.1, Option.some.inj h.2⟩
  have h₁ : hofstadterF 3 1 = 1 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.2)
  have h₂ : hofstadterF 3 2 = 1 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.2)
  have h₃ : hofstadterF 3 3 = 2 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.2)
  have h₄ : hofstadterF 3 4 = 3 :=
    Option.some.inj (lookup_value (by decide) hofstadterF_small_values.2)
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h₁, h₂, h₃, h₄]
  exact ⟨hw.1, by decide, by decide, hw.2, by decide⟩

-- When k = 1 the only letter is the top letter, detected by the zero iterate.
example : hofWord 1 0 = 1 ∧ (hofstadterF 1)^[0] 1 = (hofstadterF 1)^[0] 0 + 1 := by
  obtain ⟨hl, hu⟩ := hofCount_one_succ_le.letter_bounds (k := 1) le_rfl 0
  exact ⟨le_antisymm hu hl, by rw [Function.iterate_zero_apply, Function.iterate_zero_apply]⟩

example (h : (hofstadterF 3)^[2] 4 = (hofstadterF 3)^[2] 3 + 1) : hofWord 3 3 = 3 :=
  (hofWord_eq_iff_hofstadterF_iterate_diff (k := 3) (by decide) 3).2.mpr h

end MathlibExtTest.NumberTheory.GeneralizedHofstadterFIterateSuccLeIterate
