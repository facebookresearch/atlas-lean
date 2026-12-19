/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RandomLiftReturnFluctuations
import Mathlib.Tactic

/-! # Return counts in a randomly signed two-sheet lift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walks on graphs, pp. 35–36; §3.5.1, parity labels, pp. 62–63. Vadhan uses parity tests of independent bits and studies graph walks. This trace calculation weights a supplied family of closed base walks; repeated edge occurrences use the same sign. -/

open MathlibExt.Combinatorics.RandomLiftReturnFluctuations Finset
namespace RandomLiftReturnFluctuationsTest
-- Walks with empty odd support always lift twice, including a walk immediately
-- retracing an edge. Two different edges both marked have positive product sign.
example : sign (∅ : Finset Bool) id=1 ∧ sign (univ : Finset Bool) (fun _ ↦ true)=1 := by
  norm_num [sign,Fintype.prod_bool]
end RandomLiftReturnFluctuationsTest
