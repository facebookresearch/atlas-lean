/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReducedResidueCenteredFiniteSearch
import MathlibExt.NumberTheory.ReducedResidueCenteredNonSquarefree
import Mathlib.RingTheory.Radical.NatInt

/-! # Tests for the centered progression length at nonsquarefree non-prime-powers -/

open MetaMathlibExt UniqueFactorizationMonoid

-- Modulo 18 the radical quotient wins: a maximal progression starts at -7 with step 6.
example : absLeastAPLength 18 = 3 := by
  rw [absLeastAPLength_eq_finset_sup]
  decide +kernel

-- Modulo 45 the largest-prime term wins: -2, 1, 4, 7 attain the maximum.
example : absLeastAPLength 45 = 4 := by
  rw [absLeastAPLength_eq_finset_sup]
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
