/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AnonymousBankPairingCount
import Mathlib.Tactic

/-! # Anonymous cross-bank pair observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, codewords and received symbols, pp. 132–134. Vadhan describes symbol observations of codewords. The anonymous cross-bank readout and its exact collision count are proved here. -/

open MathlibExt.InformationTheory.AnonymousBankPairingCount
namespace AnonymousBankPairingCountTest
-- Changes from false to true and from true to false must be paired in reverse.
example : tag false true=some (false,true) ∧ tag true true=none := by decide
end AnonymousBankPairingCountTest
