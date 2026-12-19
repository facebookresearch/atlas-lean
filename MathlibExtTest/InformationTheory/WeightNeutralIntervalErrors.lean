/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WeightNeutralIntervalErrors
import Mathlib.Tactic

/-! # Weight-preserving interval errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance on aligned words. The interval-flip model and its exact neutral-report count are proved here. -/

open MathlibExt.InformationTheory.WeightNeutralIntervalErrors
namespace WeightNeutralIntervalErrorsTest
-- Alternating bits have the same signed prefix height after zero and two positions.
example : height (fun t ↦ decide (t%2=1)) 0=height (fun t ↦ decide (t%2=1)) 2 := by decide +kernel
end WeightNeutralIntervalErrorsTest
