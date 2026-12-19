/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AffineRingHashFibers
import Mathlib.Tactic

/-! # Affine hashing over rings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Definition 3.21, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan proves the affine construction over a finite field. The ring-valued fiber classification and restricted-key criterion are proved here. -/

open MathlibExt.Probability.AffineRingHashFibers Finset
namespace AffineRingHashFibersTest

-- Modulo 12 the key difference 8 has a four-element annihilator. The requested output
-- difference must be a multiple of four; the intercept is fixed once a slope is chosen.
example : #(fiber (0 : ZMod 12) 8 1 5) = 4 ∧ #(fiber (0 : ZMod 12) 8 1 3) = 0 := by decide +kernel
example : ∀ u v : ZMod 12, #(fiber 0 5 u v) = 1 := by decide +kernel
-- Restricting the input set can recover field-like behavior: keys 3 and 8 differ by a unit.
example : ∀ u v : ZMod 12, #(fiber 3 8 u v) = 1 := (ideal 3 8).mpr (by decide +kernel)
end AffineRingHashFibersTest
