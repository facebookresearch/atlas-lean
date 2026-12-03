/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion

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

end MathlibExtTest.NumberTheory.GeneralizedHofstadterFIterateSuccLeIterate
