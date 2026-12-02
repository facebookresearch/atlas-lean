/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyPairs
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- The first even endpoint, including the smallest valid order.
example : IsAdmissibleLuckySet 2 {1, 2} :=
  (isAdmissibleLuckySet_pair_iff 2 1 2 (by decide) (by decide)).2 ⟨rfl, Or.inr (by decide)⟩

-- The penultimate endpoint is odd and lies strictly above the order.
example : IsAdmissibleLuckySet 4 {1, 7} :=
  (isAdmissibleLuckySet_pair_iff 4 1 7 (by decide) (by decide)).2
    ⟨rfl, Or.inl ⟨by decide, ⟨3, rfl⟩⟩⟩

example : ¬ IsAdmissibleLuckySet 4 {1, 6} := by
  rw [isAdmissibleLuckySet_pair_iff 4 1 6 (by decide) (by decide)]
  simp [Nat.odd_iff]

example : ¬ IsAdmissibleLuckySet 4 {2, 3} := by
  rw [isAdmissibleLuckySet_pair_iff 4 2 3 (by decide) (by decide)]
  simp

-- Direct witnesses test the model independently of the classification.
example : IsStirlingPermutation 4 ![1, 1, 2, 4, 4, 2, 3, 3] ∧
    stirlingLuckySet (n := 4) ![1, 1, 2, 4, 4, 2, 3, 3] = {1, 4} := by decide

example : IsStirlingPermutation 4 ![2, 2, 3, 3, 4, 4, 1, 1] ∧
    stirlingLuckySet (n := 4) ![2, 2, 3, 3, 4, 4, 1, 1] = {1, 7} := by decide

example : {S : Finset ℕ | IsAdmissibleLuckySet 1 S ∧ S.card = 2}.ncard = 0 := by
  rw [ncard_admissibleLuckySet_card_two 1 (by decide)]
  norm_num [Nat.ceil_eq_zero]

example : {S : Finset ℕ | IsAdmissibleLuckySet 4 S ∧ S.card = 2}.ncard = 5 := by
  rw [ncard_admissibleLuckySet_card_two 4 (by decide),
    (Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)).2 (by norm_num)]

example : {S : Finset ℕ | IsAdmissibleLuckySet 5 S ∧ S.card = 2}.ncard = 6 := by
  rw [ncard_admissibleLuckySet_card_two 5 (by decide),
    (Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)).2 (by norm_num)]
