/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA253187.Statement
public import OpenConjectures.NumberTheory.OeisA270966.Statement
public import OpenConjectures.NumberTheory.OeisA271026.Statement
public import OpenConjectures.NumberTheory.OeisA271099.Statement
public import OpenConjectures.NumberTheory.OeisA273021.Statement
public import OpenConjectures.NumberTheory.OeisA274274.Statement
public import OpenConjectures.NumberTheory.OeisA275150.Statement
public import OpenConjectures.NumberTheory.OeisA275409.Statement
public import OpenConjectures.NumberTheory.OeisA279612.Statement
public import OpenConjectures.NumberTheory.OeisA282091.Statement
public import OpenConjectures.NumberTheory.OeisA290472.Statement
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace OpenConjecturesTest.NumberTheory.DefinitionBoundaries

open scoped BigOperators

open OpenConjectures.NumberTheory.OeisA253187 in
theorem boundaryCheck1 : firstPentagonalValue 0 = 0 ∧ firstPentagonalValue 1 = 1 ∧
    secondPentagonalValue 1 = 2 ∧ decagonalDiscriminantIndicator 0 = 1 ∧
    decagonalDiscriminantIndicator 1 = 1 ∧ decagonalDiscriminantIndicator 2 = 0 := by
  norm_num [firstPentagonalValue, secondPentagonalValue, decagonalDiscriminantIndicator]

open OpenConjectures.NumberTheory.OeisA270966 in
theorem boundaryCheck3 : is_generalized_pentagonal 0 ∧ is_generalized_pentagonal 1 ∧
    is_generalized_pentagonal 2 ∧ ¬ is_generalized_pentagonal 3 := by
  norm_num [is_generalized_pentagonal]

open OpenConjectures.NumberTheory.OeisA271026 in
theorem boundaryCheck4 : is_A271026_w_term 0 = true ∧ is_A271026_w_term 1 = true ∧
    is_A271026_w_term 3 = false ∧
    A271026_unique_set.card = 15 ∧ 47 ∈ A271026_unique_set ∧ 8043 ∈ A271026_unique_set := by
  norm_num [is_A271026_w_term, A271026_unique_set]

open OpenConjectures.NumberTheory.OeisA271099 in
theorem boundaryCheck5 : waringCoefficientBudget 3 = 9 ∧ waringCoefficientBudget 4 = 19 ∧
    waringCoefficientBudget 5 = 37 := by norm_num [waringCoefficientBudget]

/-- Natural division computes the floor in the source coefficient formula exactly. -/
theorem powerQuotientFloor (k : ℕ) :
    ⌊((3 / 2 : ℝ) ^ k)⌋₊ = 3 ^ k / 2 ^ k := by
  rw [div_pow]
  convert Nat.floor_div_eq_div (K := ℝ) (3 ^ k) (2 ^ k) using 1; norm_cast

open OpenConjectures.NumberTheory.OeisA273021 in
theorem boundaryCheck7 : a273021_M.card = 5 ∧ a273021_S0.card = 12 ∧ 330 ∈ a273021_M := by
  norm_num [a273021_M, a273021_S0]

open OpenConjectures.NumberTheory.OeisA274274 in
theorem boundaryCheck8 : has_form_two_pow_k_times_four_m_plus_one 1 := ⟨0, 0, by norm_num⟩

open OpenConjectures.NumberTheory.OeisA275409 in
theorem boundaryCheck9 : 3 ∈ A275409_zero_set ∧ 10 ∈ A275409_zero_set ∧ 0 ∉ A275409_zero_set := by
  norm_num [A275409_zero_set]

open OpenConjectures.NumberTheory.OeisA279612 in
theorem boundaryCheck10 : Q.card = 16 ∧ 127 ∈ Q ∧ 128 ∉ Q := by norm_num [Q]

open OpenConjectures.NumberTheory.OeisA282091 in
theorem boundaryCheck11 : is_perfect_cube (-1) ∧ is_perfect_cube 0 ∧ is_perfect_cube 1 :=
  ⟨⟨-1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩

-- A negative integer must not become a square through sqrt/toNat totalization.
theorem boundaryCheck12 : ¬ IsSquare (-1 : ℤ) := by
  rintro ⟨z, hz⟩
  have := mul_self_nonneg z
  omega

open OpenConjectures.NumberTheory.OeisA290472 in
theorem boundaryCheck13 : (286 : ℕ) ∈ ({0, 1, 2, 4, 5, 9, 10, 12, 14, 16, 17, 24, 30, 34,
    66, 84, 86, 116, 124, 152, 286} : Finset ℕ) := by decide

-- A concrete omitted positive value, with positive coefficients and exponent two.
theorem boundaryCheck14 : ¬ ∃ x y z : ℕ, 7 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rintro ⟨x, y, z, h⟩
  have hx : x ≤ 2 := by nlinarith
  have hy : y ≤ 2 := by nlinarith
  have hz : z ≤ 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at h

/-- The sign guard is redundant when equality remains in the integer domain. -/
theorem integerSquareGuardRedundant (k : ℤ) :
    (0 ≤ k ∧ Int.sqrt k * Int.sqrt k = k) ↔ Int.sqrt k * Int.sqrt k = k := by
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    rw [← h]
    exact mul_self_nonneg _

end OpenConjecturesTest.NumberTheory.DefinitionBoundaries
