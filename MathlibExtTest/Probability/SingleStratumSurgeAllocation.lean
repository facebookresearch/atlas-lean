/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleStratumSurgeAllocation
import Mathlib.Tactic

/-! # Stratified mean effort under a single variance surge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for uniform oracle-mean estimation. The adversarial variance surcharge and its three-regime continuous effort allocation are derived here. -/

namespace SingleStratumSurgeAllocationTest
open MathlibExt.Probability.SingleStratumSurgeAllocation

example : bill 3 1 1=8 ∧ bill 1 3 1=8 ∧ bill 3 1 (1/2)>8 := by norm_num [bill]

end SingleStratumSurgeAllocationTest
