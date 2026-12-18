/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OddTranslateOutageSlack
import Mathlib.Tactic

/-! # Cyclic translate coverage with a silent probe

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.3, shifted acceptance sets, p. 57. Vadhan covers seeds by translates of an acceptance set. Here translates are inspection positions on a cycle and a single missing probe enlarges a consecutive hole. -/

namespace OddTranslateOutageSlackTest
open MathlibExt.Combinatorics.OddTranslateOutageSlack

example : let s := fun i : ℕ ↦ if i%3=0 then (2:ℤ) else 0
    gap 1 8 6 s 0 = 2 ∧ gap 1 8 6 s 2 = 4 := by norm_num [gap,Finset.sum_range_succ]

end OddTranslateOutageSlackTest
