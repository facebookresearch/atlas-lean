/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddPartFactorialTwoAdic

open MetaMathlibExt

-- There are two odd residues below four. The reversed second function therefore
-- has degree zero and value one, matching 2^(2-2) without the congruence theorem.
example : reverseESymm 2 (integerMultiset (oddBelowTwoPow 2)) = 1 ∧
    (2 : ℤ) ^ (2 - 2 : ℕ) = 1 := by
  have hs : oddBelowTwoPow 2 = {1, 3} := by
    ext i
    simp only [mem_oddSet, Finset.mem_insert, Finset.mem_singleton, Nat.odd_iff]
    omega
  constructor
  · rw [reverseESymm_eq, integerMultiset_card, hs]
    have hc : ({1, 3} : Finset ℕ).card - 2 = 0 := by decide
    rw [hc, Multiset.esymm_zero]
  · decide

-- The re-indexed modulus and residue at the first non-base exponent.
example : (4 : ℤ) ∣ reverseESymm 2 (integerMultiset (oddBelowTwoPow 3)) - 2 := by
  simpa using reverseESymm_two_oddSet_congr 3 (by decide)
