/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.BigOperators.LargestTerms
import Mathlib.Data.Fin.VecNotation

/-! # Tests for sums of the largest terms

* For `f = (3, 1, 4, 1)`, the set `{0, 2}` holds the two largest terms: no two terms sum to more
  than `7`, and no two terms leave less than `2`. Some set of two largest terms exists.
* With a tie, `f = (2, 2, 1)`, both `{0}` and `{1}` are sets of a largest term.
* Negative witness: `{1}` does not hold a largest term of `(3, 1, 4, 1)`.
* For the integers `c = (-3, 1, 2)`, the set `{0, 2}` of the two largest `|c_i|` leaves the
  smallest sum of squares.
-/

namespace MathlibExtTest.Algebra.Order.BigOperators.LargestTerms

open Finset

/-- The terms `3, 1, 4, 1`. -/
def f : Fin 4 → ℤ := ![3, 1, 4, 1]

theorem f_top : ∀ i ∈ ({0, 2} : Finset (Fin 4)), ∀ j ∉ ({0, 2} : Finset (Fin 4)), f j ≤ f i := by
  decide

example (t : Finset (Fin 4)) (ht : #t = 2) : ∑ i ∈ t, f i ≤ 7 := by
  have h := sum_le_sum_of_forall_le_of_card_eq f_top (by rw [ht]; rfl)
  simpa [f] using h

example (t : Finset (Fin 4)) (ht : #t = 2) : 2 ≤ ∑ i ∈ tᶜ, f i := by
  have h := forall_sum_compl_le_iff_forall_le.2 f_top t (by rw [ht]; rfl)
  rw [show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide] at h
  simpa [f] using h

example : ∃ s : Finset (Fin 4), #s = 2 ∧ ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i :=
  exists_card_eq_forall_le f (by simp)

-- Ties: with `(2, 2, 1)`, both `{0}` and `{1}` have the largest sum among the singletons.
example : (∀ t : Finset (Fin 3), #t = #({0} : Finset (Fin 3)) →
      ∑ i ∈ t, (![2, 2, 1] : Fin 3 → ℤ) i ≤ ∑ i ∈ {0}, (![2, 2, 1] : Fin 3 → ℤ) i) ∧
    (∀ t : Finset (Fin 3), #t = #({1} : Finset (Fin 3)) →
      ∑ i ∈ t, (![2, 2, 1] : Fin 3 → ℤ) i ≤ ∑ i ∈ {1}, (![2, 2, 1] : Fin 3 → ℤ) i) :=
  ⟨forall_sum_le_iff_forall_le.2 (by decide), forall_sum_le_iff_forall_le.2 (by decide)⟩

-- Negative witness: `{1}` does not hold a largest term, so some singleton has a larger sum.
example : ¬ ∀ t : Finset (Fin 4), #t = #({1} : Finset (Fin 4)) →
    ∑ i ∈ t, f i ≤ ∑ i ∈ {1}, f i := by
  rw [forall_sum_le_iff_forall_le]
  decide

-- Squares: keeping the two largest `|c_i|` of `(-3, 1, 2)` leaves the smallest remainder `1`.
example (t : Finset (Fin 3)) (ht : #t = 2) :
    ∑ i ∈ ({0, 2} : Finset (Fin 3))ᶜ, (![-3, 1, 2] : Fin 3 → ℤ) i ^ 2 ≤
      ∑ i ∈ tᶜ, (![-3, 1, 2] : Fin 3 → ℤ) i ^ 2 :=
  forall_sum_compl_sq_le_iff_forall_abs_le.2 (by decide) t (by rw [ht]; rfl)

end MathlibExtTest.Algebra.Order.BigOperators.LargestTerms
