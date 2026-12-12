/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DyadicTicketOutputTails
import Mathlib.Tactic

/-! # Variable-length exact extraction from uniform tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.1 and the biased-source example, pp. 167–169. Vadhan defines deterministic extractors with a fixed output size. This result instead discloses a variable output length and requires exact fairness at each attained length. -/

open MathlibExt.Probability.DyadicTicketOutputTails
namespace DyadicTicketOutputTailsTest
-- Thirteen tickets produce one empty output, one full set of four two-bit words and
-- one full set of eight three-bit words. No one-bit output is needed.
example : pack 3 13=[1,0,1,1] ∧ mass ((pack 3 13).drop 2)=3 := by decide +kernel
end DyadicTicketOutputTailsTest
