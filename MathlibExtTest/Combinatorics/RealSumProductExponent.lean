/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.RealSumProductExponent

/-! # Tests for the real sum-product exponent -/

open MathlibExt.Combinatorics.RealSumProductExponentWanted
open scoped Pointwise

-- At cardinalities zero and one, the logarithmic denominator vanishes.
example (M : ℕ) : Real.log (M : ℝ) / Real.log ((∅ : Finset ℝ).card : ℝ) = 0 := by
  simp

example (M : ℕ) (x : ℝ) : Real.log (M : ℝ) / Real.log (({x} : Finset ℝ).card : ℝ) = 0 := by
  simp

-- The sums of 0 and 1 give three distinct values, and their products give two.
example :
    let A : Finset ℝ := {0, 1}
    max (A + A).card (A * A).card = 3 := by
  intro A
  have hs : A + A = {0, 1, 2} := by
    ext x
    simp [A, Finset.mem_add, eq_comm, one_add_one_eq_two, or_assoc]
  have hp : A * A = A := by
    ext x
    simp [A, Finset.mem_mul, eq_comm]
  rw [hs, hp]
  norm_num [A, Finset.card_insert_of_notMem]

example : trivialLowerBound ∧ erdosSzemerediHistoricalUpperBound :=
  ⟨trivialLowerBound_holds, erdosSzemerediHistoricalUpperBound_holds⟩

example : epsilonUniformLowerGrowthCharacterization :=
  epsilonUniformLowerGrowthCharacterization_holds

example : solymosiFourThirdsLowerBound := solymosiFourThirdsLowerBound_holds

-- Every ratio at sufficiently large cardinalities beats any fixed exponent below the liminf.
example {t : ℝ} (ht : t < Filter.liminf sumProductLevelMinimum Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r ∈ fixedCardinalityRatios n, t < r := by
  filter_upwards [Filter.eventually_lt_of_lt_liminf ht sumProductLevelMinimum_isBoundedUnder_ge]
    with n hn r hr
  exact hn.trans_le ((sumProductLevelMinimum_isLeast n).2 hr)

-- For A = {1, 3}, verify the finite 5/4 inequality (with constant 1) by taking fourth powers.
example :
    let A : Finset ℝ := {1, 3}
    A.card ^ 5 ≤ (max (A + A).card (A * A).card) ^ 4 := by
  intro A
  have hs : A + A = {2, 4, 6} := by
    ext y
    simp only [A, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, and_or_left, exists_or, exists_eq_left]
    norm_num [or_assoc, eq_comm]
  have hp : A * A = {1, 3, 9} := by
    ext y
    simp only [A, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, and_or_left, exists_or, exists_eq_left]
    norm_num [or_assoc, eq_comm]
  rw [hs, hp]
  norm_num [A, Finset.card_insert_of_notMem]

example : elekesLowerBound := elekesLowerBound_holds
