/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.EisensteinCriterionUFD
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Tests for Eisenstein's criterion over a unique factorization domain

`X ^ 2 - 2` is Eisenstein at `2`, so it is irreducible over `ℚ`.
-/

namespace MathlibExtTest.RingTheory.Polynomial.EisensteinCriterionUFD

open MetaMathlibExt _root_.Polynomial

example : Irreducible ((X ^ 2 - C 2 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hdeg : (X ^ 2 - C 2 : ℤ[X]).natDegree = 2 := natDegree_X_pow_sub_C (2 : ℤ)
  refine irreducible_map_fraction_of_eisenstein ℚ _ (by rw [hdeg]; norm_num) 2
    (Prime.irreducible Int.prime_two) ?_ ?_ ?_
  · rw [leadingCoeff_X_pow_sub_C (by norm_num)]
    norm_num
  · rw [hdeg]
    intro i hi
    interval_cases i <;> simp [coeff_X_pow]
  · simp

end MathlibExtTest.RingTheory.Polynomial.EisensteinCriterionUFD
