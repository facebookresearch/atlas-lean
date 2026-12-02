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

-- Check a hand-enumerated candidate using bounded coefficient tuples, not sumset reduction.
private theorem check_sums {k : ℕ} (a : Fin k → ℤ) (r : Fin k → ℕ) (h : ℕ) (S : Finset ℤ)
    (hsub : ∀ s : (i : Fin k) → Fin (r i + 1), (∑ i, (s i).val) = h →
      (∑ i, (s i).val • a i) ∈ S)
    (hsup : ∀ x ∈ S, ∃ s : (i : Fin k) → Fin (r i + 1),
      (∑ i, (s i).val) = h ∧ (∑ i, (s i).val • a i) = x) :
    generalizedHFoldSumset a r h = S := by
  ext x
  rw [generalizedHFoldSumset_eq_image_coefficients]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, htotal, rfl⟩
    exact hsub s htotal
  · exact hsup x

private theorem indices_mixed_capacity :
    generalizedHFoldSumset (fun i : Fin 3 => (i.val : ℤ)) ![2, 3, 2] 3 =
      {1, 2, 3, 4, 5} := by
  apply check_sums <;> decide +kernel

-- Both extremal choices partially fill the middle coordinate.
example (a : Fin 3 → ℤ) (ha : StrictMono a) :
    5 ≤ (generalizedHFoldSumset a ![2, 3, 2] 3).card := by
  have lower := (yangChen_card_generalizedHFoldSumset_ge ![2, 3, 2] (by decide) 3
    (by decide) (by decide)).1 a ha
  have hab := (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices ![2, 3, 2] (by decide) 3
    (by decide) (by decide)).2
  rw [indices_mixed_capacity] at hab
  have he : (({1, 2, 3, 4, 5} : Finset ℤ).card : ℤ) = 5 := by decide
  rw [he] at hab
  rw [← hab] at lower
  exact_mod_cast lower

-- A translated interval attains the five-element bound.
example : generalizedHFoldSumset ![(-1 : ℤ), 0, 1] ![2, 3, 2] 3 = Finset.Icc (-2) 2 := by
  apply check_sums <;> decide +kernel

-- At full capacity both greedy choices use every copy, including repeated terms.
example : yangChenBound ![2, 1] 3 = 1 ∧
    generalizedHFoldSumset ![(-3 : ℤ), 4] ![2, 1] 3 = {-2} := by
  constructor
  · rw [← (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices ![2, 1] (by decide) 3
      (by decide) (by decide)).2]
    rw [show generalizedHFoldSumset (fun i : Fin 2 => (i.val : ℤ)) ![2, 1] 3 = {1} by
      apply check_sums <;> decide +kernel]
    simp
  · apply check_sums <;> decide +kernel

-- With one copy of the middle term the pair sums and the doubled last term are distinct.
private theorem single_middle_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 1, 2] 2 = {0, 3, 5, 8} := by
  apply check_sums <;> decide +kernel

-- The extra middle copy adds 2, distinct from all three pair sums.
private theorem unequal_double_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 2, 1] 2 = {0, 2, 3, 5} := by
  apply check_sums <;> decide +kernel

-- With equal gaps the new sum collides with the sum of the endpoints.
private theorem equal_double_sums :
    generalizedHFoldSumset ![(-1 : ℤ), 1, 3] ![1, 2, 1] 2 = {0, 2, 4} := by
  apply check_sums <;> decide +kernel

-- The independent count for the reference tuple gives the bound at this capacity.
private theorem double_middle_bound : yangChenBound ![1, 2, 1] 2 = 3 := by
  rw [← (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices ![1, 2, 1] (by decide) 2
    (by decide) (by decide)).2]
  rw [show generalizedHFoldSumset (fun i : Fin 3 => (i.val : ℤ)) ![1, 2, 1] 2 = {1, 2, 3} by
    apply check_sums <;> decide +kernel]
  decide

example : yangChenBound ![1, 2, 1] 2 <
    (generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 2, 1] 2).card := by
  rw [double_middle_bound, unequal_double_sums]
  decide

example : ((generalizedHFoldSumset ![(-1 : ℤ), 1, 3] ![1, 2, 1] 2).card : ℤ) =
    yangChenBound ![1, 2, 1] 2 := by
  rw [double_middle_bound, equal_double_sums]
  decide

private theorem strictMono_unequal : StrictMono (![(-1 : ℤ), 1, 4] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem strictMono_equal : StrictMono (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

-- Check the one-middle-copy equality without using the inverse theorem.
example : ((generalizedHFoldSumset ![(-1 : ℤ), 1, 4] ![1, 1, 2] 2).card : ℤ) =
    yangChenBound ![1, 1, 2] 2 := by
  rw [single_middle_sums, yangChenBound_one_one_two_two]
  decide

example : (Set.range (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ)).IsAPOfLength 3 :=
  (Set.IsAPOfLength.range_fin_three_iff strictMono_equal).2 (by decide)

example : ¬ (Set.range (![(-1 : ℤ), 1, 4] : Fin 3 → ℤ)).IsAPOfLength 3 := by
  rw [Set.IsAPOfLength.range_fin_three_iff strictMono_unequal]
  decide

-- The public theorem identifies the bound with the independently counted four sums.
example : yangChenBound ![1, 1, 2] 2 = 4 := by
  have he := (yangChen_card_generalizedHFoldSumset_eq_three _ strictMono_unequal ![1, 1, 2]
    (by decide) 2 (by decide) (by decide)).1 rfl
  rw [single_middle_sums] at he
  exact he.symm.trans (by decide)

-- The equality criterion recognizes the progression from the independently computed count.
example : (Set.range (![(-1 : ℤ), 1, 3] : Fin 3 → ℤ)).IsAPOfLength 3 := by
  apply ((yangChen_card_generalizedHFoldSumset_eq_three _ strictMono_equal ![1, 2, 1]
    (by decide) 2 (by decide) (by decide)).2 (by decide)).mp
  rw [double_middle_bound, equal_double_sums]
  decide
