/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleReversalObservationCount
import Mathlib.Tactic

/-! # Distinct one-reversal observations of a word

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133, as background on Hamming distance and decoding. The count of one-reversal observations is derived here. These are arbitrary-alphabet words with repeated symbols, not permutation pattern classes, and the operation reverses a whole interval. -/

open MathlibExt.InformationTheory.SingleReversalObservationCount Finset
namespace SingleReversalObservationCountTest
-- In the word 0,1,2,0 reversing all four gives the same word as reversing only the
-- middle two. The two outer zeroes are trimmed, not charged as a second observation.
private def x (i : ℕ) := i%3
example : rev x 0 3=rev x 1 2 := by
  funext i; by_cases h : i ≤ 3
  · interval_cases i <;> decide +kernel
  · simp [rev,show ¬i ≤ 2 by omega,h]
end SingleReversalObservationCountTest
