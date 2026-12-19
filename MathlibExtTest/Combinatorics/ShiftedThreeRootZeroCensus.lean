/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ShiftedThreeRootZeroCensus
import Mathlib.Tactic

/-! # Shifted joint zero tests for three roots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial identity testing and evaluation, pp. 10–14. Vadhan tests polynomial identities by evaluating at sampled points. The paired integer tests and the three-root reconstruction up to reflection and translation are proved here. -/

namespace ShiftedThreeRootZeroCensusTest
open MathlibExt.Combinatorics.ShiftedThreeRootZeroCensus
example : census 2 4 6 2=2 ∧ census 2 4 6 4=1 := by decide
end ShiftedThreeRootZeroCensusTest
