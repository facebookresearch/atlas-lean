/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksSelfConvolution

/-! # Tests for Fibonacci walk counts -/

namespace MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted

-- Length zero has only the even index.
example : evenFibWalkCount 0 = 1 ∧ oddFibWalkCount 0 = 0 := by decide +kernel

-- Length one is the smallest length covered by the theorem.
example : evenFibWalkCount 1 = oddFibWalkCount 1 :=
  evenFibWalkCount_odd_length_eq_oddFibWalkCount 1 le_rfl

-- At length five the three distinct summands are paired by reflection.
example : evenFibWalkCount 5 = 19 ∧ oddFibWalkCount 5 = 19 := by decide +kernel

example : higherFibWalk fibQ 2 5 = 38 ∧ fibWalkCount 5 = 38 := by decide +kernel

example : IsStandardHigherFib 1 (fun _ => 1) := by
  simp [IsStandardHigherFib, IsHigherFibRecurrence]

example : weightedHigherFibMomentSum fibQ 2 (-1) 1 2 = 0 := by decide
example : weightedHigherFibMomentSum fibQ 2 2 1 2 = 18 := by decide +kernel

-- Order one at the boundary: the standard sequence is constant and w₀ = 1, w₁ = 2.
example : (2 : ℚ) * higherFibWalk (fun _ => 1) 1 1 -
    2 * higherFibWalk (fun _ => 1) 1 0 = 2 := by
  have h : IsStandardHigherFib 1 (fun _ => 1) := by
    simp [IsStandardHigherFib, IsHigherFibRecurrence]
  have hrec := higherFibWalk_recurrence
    (m := 1) (hm := le_rfl) (F := fun _ => 1) (hF := h) (n := 0)
  norm_num at hrec
  exact hrec

-- At noninitial length, both shifted Fibonacci endpoints have distinct, nontrivial values.
example : (3 : ℚ) * higherFibWalk fibQ 2 6 - 4 * higherFibWalk fibQ 2 5 = 61 := by
  have hrec := higherFibWalk_recurrence
    (m := 2) (hm := by decide) (F := fibQ) (hF := isStandardHigherFib_two_fibQ) (n := 5)
  calc
    _ = ((5 : ℚ) + 2 + 2) * fibQ ((5 : ℤ) + 2) - (5 + 2) * fibQ ((5 : ℤ) + 2 - 1) := by
      norm_num at hrec ⊢
      exact hrec
    _ = 61 := by decide +kernel

end MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted
