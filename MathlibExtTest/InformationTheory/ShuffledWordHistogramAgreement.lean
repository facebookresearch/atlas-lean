/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ShuffledWordHistogramAgreement
import Mathlib.Tactic

/-! # Best agreement when positions are shuffled

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan's distance is relative (the fraction of differing coordinates, with no shuffling); here we count matching sites after permuting positions, without dividing by the length. The exact optimization over position permutations is derived here, not over alphabet relabelings. -/

open MathlibExt.InformationTheory.ShuffledWordHistogramAgreement Finset
namespace ShuffledWordHistogramAgreementTest
-- Two zeroes and one one versus one zero and two ones. Swapping positions zero and two
-- increases agreements from zero to two, but the unmatched multiplicity cannot disappear.
private def x : Fin 3 → Bool := ![false,false,true]
private def y : Fin 3 → Bool := ![true,true,false]
example : (hits x y (Equiv.refl _)).card = 0 ∧ (hits x y (Equiv.swap 0 2)).card = 2 := by
  decide +kernel
end ShuffledWordHistogramAgreementTest
