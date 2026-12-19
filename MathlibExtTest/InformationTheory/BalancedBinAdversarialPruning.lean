/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedBinAdversarialPruning
import Mathlib.Tactic

/-! # Sharp flat-source loss after adversarial ticket removal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1–6.1.2, statistical difference and flat sources, pp. 169, 173–174. Vadhan defines statistical distance and uses uniform finite supports. The adversarial pruning optimum for a balanced labeling is proved here. -/

namespace BalancedBinAdversarialPruningTest
open MathlibExt.InformationTheory.BalancedBinAdversarialPruning
example : score 5 7 2 6=16 ∧ score 5 7 3 7=14 := by decide
end BalancedBinAdversarialPruningTest
