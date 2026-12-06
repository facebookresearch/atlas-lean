/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace MathlibExtTest.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd

open MetaMathlibExt

-- Meeting the diagonal at 2 forces the zigzag switch before 2,
-- so the walk started at 3 equals the diagonal at 4 and 5.
example : gobelResidueWalk 5 3 4 = 4 ∧ gobelResidueWalk 5 3 5 = 5 := by
  have h1 := gobelResidueWalk_one 5 3
  have h2 : gobelResidueWalk 5 3 2 = 2 := by
    rw [gobelResidueWalk_succ_of_between 5 3 1 (by decide) (by rw [h1]; decide), h1]
    norm_num
  have hzig :=
    diagonal_isZigzagBelow_gobelResidueWalk_of_odd 5 3 (by decide) ⟨2, rfl⟩ ⟨1, rfl⟩ (by decide)
  have hmeet : (2 : ℤ) = (gobelResidueWalk 5 3 2 : ℤ) := by exact_mod_cast h2.symm
  have htail (n : ℕ) (hn : 2 ≤ n) (hn5 : n ≤ 5) : gobelResidueWalk 5 3 n = n := by
    have heq : (n : ℤ) = (gobelResidueWalk 5 3 n : ℤ) :=
      hzig.eq_of_eq (by decide : 1 ≤ 2) hn hn5 hmeet
    exact_mod_cast heq.symm
  exact ⟨htail 4 (by decide) (by decide), htail 5 (by decide) le_rfl⟩

-- The quadratic residues modulo 7 are 1, 2 and 4. Compare the walk and the
-- antidiagonal independently: the first four heights are strict, then three agree.
example : (gobelResidueWalk 7 2 1 : ℤ) < 7 - 1 ∧
    (gobelResidueWalk 7 2 2 : ℤ) < 7 - 2 ∧
    (gobelResidueWalk 7 2 3 : ℤ) < 7 - 3 ∧
    (gobelResidueWalk 7 2 4 : ℤ) < 7 - 4 ∧
    (gobelResidueWalk 7 2 5 : ℤ) = 7 - 5 ∧
    (gobelResidueWalk 7 2 6 : ℤ) = 7 - 6 ∧
    (gobelResidueWalk 7 2 7 : ℤ) = 7 - 7 := by
  have h1 := gobelResidueWalk_one 7 2
  have h2 : gobelResidueWalk 7 2 2 = 3 := by
    rw [gobelResidueWalk_succ_of_between 7 2 1 (by decide) (by rw [h1]; decide), h1]
    norm_num
  have h3 : gobelResidueWalk 7 2 3 = 2 := by
    rw [gobelResidueWalk_succ_of_between 7 2 2 (by decide) (by rw [h2]; decide), h2]
    norm_num
  have h4 : gobelResidueWalk 7 2 4 = 1 := by
    rw [gobelResidueWalk_succ_of_between 7 2 3 (by decide) (by rw [h3]; decide), h3]
    norm_num
  have h5 : gobelResidueWalk 7 2 5 = 2 := by
    rw [gobelResidueWalk_succ_of_between 7 2 4 (by decide) (by rw [h4]; decide), h4]
    norm_num
  have h6 : gobelResidueWalk 7 2 6 = 1 := by
    rw [gobelResidueWalk_succ_of_between 7 2 5 (by decide) (by rw [h5]; decide), h5]
    norm_num
  have h7 : gobelResidueWalk 7 2 7 = 0 := by
    rw [gobelResidueWalk_succ_of_between 7 2 6 (by decide) (by rw [h6]; decide), h6]
    norm_num
  norm_num [h1, h2, h3, h4, h5, h6, h7]

-- At the smallest prime in the theorem, the zero start is absorbing.
example : (gobelResidueWalk 3 0 1 : ℤ) < 3 - 1 ∧
    (gobelResidueWalk 3 0 2 : ℤ) < 3 - 2 ∧ (gobelResidueWalk 3 0 3 : ℤ) = 3 - 3 := by
  have h1 := gobelResidueWalk_one 3 0
  have h2 := gobelResidueWalk_succ_of_eq_zero 3 0 1 (by decide) h1
  have h3 := gobelResidueWalk_succ_of_eq_zero 3 0 2 (by decide) h2
  norm_num [h1, h2, h3]

example : IsZigzagBelow 7 (fun n => gobelResidueWalk 7 2 n) (fun n => (7 : ℤ) - n) :=
  gobelResidueWalk_isZigzagBelow_antidiagonal_of_three_mod_four 7 2 (by decide)
    (by decide) ⟨1, rfl⟩ (by decide)

end MathlibExtTest.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd
