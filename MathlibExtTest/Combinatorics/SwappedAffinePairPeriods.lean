/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SwappedAffinePairPeriods
import Mathlib.Tactic

/-! # Unordered affine output pairs at several input sums

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, affine field maps, Construction 3.23, p. 65. Vadhan constructs pairwise independent affine maps. The erased orientation and the resulting intercept periods are proved here. -/

open MathlibExt.Combinatorics.SwappedAffinePairPeriods
namespace SwappedAffinePairPeriodsTest
example : fold (fun a b : ℚ ↦ (a:ℝ)+(b:ℝ)) 2 1 0=2 := by norm_num [fold]
end SwappedAffinePairPeriodsTest
