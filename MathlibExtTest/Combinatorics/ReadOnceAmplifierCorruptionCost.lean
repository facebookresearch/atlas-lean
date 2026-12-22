/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ReadOnceAmplifierCorruptionCost
import Mathlib.Tactic

/-! # Adversarial robustness of read-once repetition formulas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions and error reduction, pp. 22–23; §3.5.4, pp. 68–69. Vadhan discusses probabilistic error reduction. This deterministic cost certificate concerns corruptions after leaf results are given, not independent errors or reused leaves. -/

open MathlibExt.Combinatorics.ReadOnceAmplifierCorruptionCost
namespace ReadOnceAmplifierCorruptionCostTest
-- To defeat this true OR gate both branches must fail. Breaking its left AND costs the
-- cheaper of two prices, three; the other branch costs four, for a total of seven.
private def t : Tree := .either (.both (.leaf true 8) (.leaf true 3)) (.leaf true 4)
example : original t = true ∧ price t false = 7 ∧ price t true = 0 := by decide +kernel
end ReadOnceAmplifierCorruptionCostTest
