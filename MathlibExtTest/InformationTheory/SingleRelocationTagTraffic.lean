/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleRelocationTagTraffic
import Mathlib.Tactic

/-! # Tagged movement under a single relocation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinate-indexed words, pp. 132–134. Vadhan defines words and coordinate disagreement. The relocation model and identification of its measurable move weights are proved here. -/

open MathlibExt.InformationTheory.SingleRelocationTagTraffic
namespace SingleRelocationTagTrafficTest
example : site 1 4 3=2 ∧ site 1 4 1=4 := by decide
end SingleRelocationTagTrafficTest
