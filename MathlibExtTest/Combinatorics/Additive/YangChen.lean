/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Additive.YangChen

open MetaMathlibExt

-- Both extremal choices partially fill the middle coordinate.
example (a : Fin 3 → ℤ) (ha : StrictMono a) :
    5 ≤ (generalizedHFoldSumset a ![2, 3, 2] 3).card := by
  have lower := (yangChen_card_generalizedHFoldSumset_ge ![2, 3, 2] (by decide) 3
    (by decide) (by decide)).1 a ha
  rw [show yangChenBound ![2, 3, 2] 3 = 5 by decide] at lower
  exact_mod_cast lower

-- A translated interval attains the five-element bound.
example : generalizedHFoldSumset ![(-1 : ℤ), 0, 1] ![2, 3, 2] 3 = Finset.Icc (-2) 2 := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- At full capacity both greedy choices use every copy, including repeated terms.
example : yangChenBound ![2, 1] 3 = 1 ∧
    generalizedHFoldSumset ![(-3 : ℤ), 4] ![2, 1] 3 = {-2} := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- With one copy of the middle term the pair sums and the doubled last term are distinct.
private theorem single_middle_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 1, 2] 2 = {0, 3, 5, 8} := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- Two copies of the middle term give an extra sum when the gaps differ.
private theorem unequal_double_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 2, 1] 2 = {0, 2, 3, 5} := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

-- With equal gaps the doubled middle term collides with the sum of the endpoints.
private theorem equal_double_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 3] ![1, 2, 1] 2 = {0, 2, 4} := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  decide

example : yangChenBound ![1, 2, 1] 2 <
    (generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 2, 1] 2).card := by
  rw [unequal_double_sums]
  decide

private theorem strictMono_unequal : StrictMono (![(-1 : ℤ), 1, 4] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem strictMono_equal : StrictMono (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

example : (Set.range (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ)).IsAPOfLength 3 :=
  (Set.IsAPOfLength.range_fin_three_iff strictMono_equal).2 (by decide)

example : ¬ (Set.range (![(-1 : ℤ), 1, 4] : Fin 3 → ℤ)).IsAPOfLength 3 := by
  rw [Set.IsAPOfLength.range_fin_three_iff strictMono_unequal]
  decide

-- The one-copy clause identifies the bound with the independently enumerated four sums.
example : yangChenBound ![1, 1, 2] 2 = 4 := by
  have he := (yangChen_card_generalizedHFoldSumset_eq_three _ strictMono_unequal ![1, 1, 2]
    (by decide) 2 (by decide) (by decide)).1 rfl
  rw [single_middle_sums] at he
  exact he.symm.trans (by decide)

-- The two-copy clause recognizes the progression from the independently enumerated sumset.
example : (Set.range (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ)).IsAPOfLength 3 := by
  apply ((yangChen_card_generalizedHFoldSumset_eq_three _ strictMono_equal ![1, 2, 1]
    (by decide) 2 (by decide) (by decide)).2 (by decide)).mp
  rw [equal_double_sums]
  decide
