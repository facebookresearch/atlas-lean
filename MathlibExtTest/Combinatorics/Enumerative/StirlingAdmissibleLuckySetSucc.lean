/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement
import MathlibExt.Combinatorics.Enumerative.StirlingLuckySetComputation

open MetaMathlibExt

-- At order one, 11 parks in spots 1 and 2, and only the first car is lucky.
example : stirlingLuckySet (n := 1) ![1, 1] = {1} := by
  have h := stirlingLuckySet_basic 1 (by decide) ![1, 1] (by decide)
  symm
  apply Finset.eq_of_subset_of_card_le _ (by simpa using h.2.2.2)
  exact Finset.singleton_subset_iff.mpr h.1

-- Appending two 2s gives 1122. Its two new cars park in spots 3 and 4.
example : IsStirlingPermutation 2 ![1, 1, 2, 2] ∧
    stirlingLuckySet (n := 2) ![1, 1, 2, 2] = {1} :=
  ⟨by decide, stirlingLuckySet_small.1⟩

-- Shifting and appending two 1s gives 2211, which parks in spots 2, 3, 1, 4.
example : stirlingLuckySet (n := 2) ![2, 2, 1, 1] = {1, 3} := by
  have hw : IsStirlingPermutation 2 ![2, 2, 1, 1] := by decide
  have h := stirlingLuckySet_basic 2 (by decide) ![2, 2, 1, 1] hw
  have h3 := (stirling_penultimate_lucky_iff 2 ![2, 2, 1, 1] hw 2 (by decide)).mpr (by decide)
  symm
  apply Finset.eq_of_subset_of_card_le _ (by simpa using h.2.2.2)
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact h.1
  · obtain rfl := Finset.mem_singleton.mp hi
    exact h3

example (h : IsAdmissibleLuckySet 1 {1}) :
    IsAdmissibleLuckySet 2 {1} ∧ IsAdmissibleLuckySet 2 {3, 1} :=
  h.succ 1 (by decide) {1}

-- The cars in 2211 park at 2, 3, 1, 4.
private theorem orderTwoFixture :
    stirlingLuckySet (n := 2) ![2, 2, 1, 1] = {1, 3} ∧ IsAdmissibleLuckySet 2 {1, 3} := by
  have hw : IsStirlingPermutation 2 ![2, 2, 1, 1] :=
    IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)
  exact stirlingLuckySet_of_greedy_assignment hw ![1, 2, 0, 3] {1, 3} (by decide) (by decide)

-- In 221133, the last two cars take 5 and 6, leaving cars 1 and 3 as the only lucky cars.
example : stirlingLuckySet (n := 3) ![2, 2, 1, 1, 3, 3] = {1, 3} := by
  have hw : IsStirlingPermutation 3 ![2, 2, 1, 1, 3, 3] :=
    IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)
  exact (stirlingLuckySet_of_greedy_assignment hw ![1, 2, 0, 3, 4, 5] {1, 3}
    (by decide) (by decide)).1

-- The cars in 332211 take 3, 4, 2, 5, 1, 6, so car 5 joins cars 1 and 3.
example : stirlingLuckySet (n := 3) ![3, 3, 2, 2, 1, 1] = {1, 3, 5} := by
  have hw : IsStirlingPermutation 3 ![3, 3, 2, 2, 1, 1] :=
    IsStirlingPermutation.of_count_ofFn (by decide) (by decide) (by decide)
  exact (stirlingLuckySet_of_greedy_assignment hw ![2, 3, 1, 4, 0, 5] {1, 3, 5}
    (by decide) (by decide)).1

example : IsAdmissibleLuckySet 3 {1, 3} ∧ IsAdmissibleLuckySet 3 {1, 3, 5} := by
  rw [← (show insert (2 * 2 + 1) ({1, 3} : Finset ℕ) = {1, 3, 5} by decide)]
  exact orderTwoFixture.2.succ 2 (by decide) {1, 3}
