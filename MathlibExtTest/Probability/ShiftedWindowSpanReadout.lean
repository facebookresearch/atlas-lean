/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ShiftedWindowSpanReadout
import Mathlib.Tactic

/-! # Panel span from translated interval captures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite oracle samples, p. 24; §6.1.1, event probabilities, p. 169. Vadhan studies finite oracle samples and event tests. The padded window protocol, inversion and identification of span laws are proved here. -/

open MathlibExt.Probability.ShiftedWindowSpanReadout
namespace ShiftedWindowSpanReadoutTest
-- A panel spanning from 2 through 4 fits in two translated windows of width four.
example : covers 4 2 4 4 = true ∧ covers 4 2 4 5 = true ∧ covers 4 2 4 6 = false := by decide
end ShiftedWindowSpanReadoutTest
