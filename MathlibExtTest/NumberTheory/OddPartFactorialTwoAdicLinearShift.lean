/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddPartFactorialTwoAdic

/-!
# Tests for translating the odd numbers below a power of two
-/

open MetaMathlibExt

private theorem small_odd_sets : oddBelowTwoPow 2 = {1, 3} ∧ oddBelowTwoPow 3 = {1, 3, 5, 7} := by
  constructor <;> ext i <;>
    simp only [mem_oddSet, Finset.mem_insert, Finset.mem_singleton, Nat.odd_iff] <;> omega

-- At the lower bound, the products are 35 and 3. The modulus 32 is sharp here.
example : (∏ i ∈ oddBelowTwoPow 2, (1 * (2 : ℤ) ^ 2 + (i : ℤ))) = 35 ∧
    (∏ i ∈ oddBelowTwoPow 2, (i : ℤ)) = 3 := by
  rw [small_odd_sets.1]
  decide

-- Translating 1, 3, 5, 7 by -16 gives -15, -13, -11, -9. Both products have residue 105.
example : (∏ i ∈ oddBelowTwoPow 3, (-2 * (2 : ℤ) ^ 3 + (i : ℤ))) % 256 = 105 ∧
    (∏ i ∈ oddBelowTwoPow 3, (i : ℤ)) % 256 = 105 := by
  rw [small_odd_sets.2]
  decide

example : (256 : ℤ) ∣ (∏ i ∈ oddBelowTwoPow 3, (-16 + (i : ℤ))) -
    ∏ i ∈ oddBelowTwoPow 3, (i : ℤ) := by
  simpa only [show (-2 : ℤ) * 2 ^ 3 = -16 by decide,
    show (2 : ℤ) ^ (3 * 3 - 1) = 256 by decide] using
    oddSet_product_linear_shift_congr (-2) 3 (by decide)
