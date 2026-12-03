/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedResidueCenteredNonSquarefree
import MathlibExt.NumberTheory.ReducedResidueFiniteSearch
import Mathlib.RingTheory.Radical.NatInt

/-! # Tests for the centered progression length at nonsquarefree non-prime-powers -/

open MetaMathlibExt UniqueFactorizationMonoid

-- The finite search also works outside the centered window: 1, 2, 3, 4 modulo 5.
example : longestAPLength 0 5 = 4 := by
  rw [longestAPLength_eq_finset_sup]
  decide +kernel

-- Modulo 18 the radical quotient wins: a maximal progression starts at -7 with step 6.
example : longestAPLength (-⌈(18 : ℚ) / 2⌉) 18 = 3 := by
  rw [longestAPLength_eq_finset_sup]
  decide +kernel

-- Modulo 45 the largest-prime term wins: -2, 1, 4, 7 attain the maximum.
example : longestAPLength (-⌈(45 : ℚ) / 2⌉) 45 = 4 := by
  rw [longestAPLength_eq_finset_sup]
  decide +kernel

-- The new public theorem gives the same values from the radical and largest prime factor.
example : absLeastAPLength 18 = 3 := by
  rw [absLeastAPLength_of_not_squarefree_of_not_isPrimePow (by decide) (by decide +kernel)
    (by decide +kernel), Nat.radical_eq_prod_primeFactors]
  decide +kernel

example : absLeastAPLength 45 = 4 := by
  rw [absLeastAPLength_of_not_squarefree_of_not_isPrimePow (by decide) (by decide +kernel)
    (by decide +kernel), Nat.radical_eq_prod_primeFactors]
  decide +kernel
