/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OpposedBankSingletonBlindDegree
import Mathlib.Tactic

/-! # Opposed activation of two key banks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 4.10(1), p. 126. Vadhan asks about neighbors hit by one member of a set. The model here records expected singleton hits as the two activation rates vary. -/

namespace OpposedBankSingletonBlindDegreeTest
open MathlibExt.Combinatorics.OpposedBankSingletonBlindDegree

example : let c := fun j : ℕ ↦ if j=1 then (1:ℝ) else 0
    report 2 c 1 2 = 0 ∧ report 2 c (1/2) (1/4) ≠ 0 := by
  norm_num [report, Finset.sum_range_succ]

end OpposedBankSingletonBlindDegreeTest
