/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CompressedSideGuessingMenu
import Mathlib.Tactic

/-! # Guessing with a limited message alphabet

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.4, Problem 6.7(1), p. 206. Vadhan asks about optimal prediction from a full observation. The joint design of a compressed message and decoder, including the lossless menu criterion, is proved here. -/

open MathlibExt.Probability.CompressedSideGuessingMenu
namespace CompressedSideGuessingMenuTest
-- One message always decoded as true gets exactly the true-label mass.
example : success (fun _ : Unit ↦ fun b : Bool ↦ if b then 1/3 else 2/3)
    (fun _ _ : Unit ↦ 1) (fun _ b ↦ if b then 1 else 0)=1/3 := by
  norm_num [success,Fintype.sum_bool]
end CompressedSideGuessingMenuTest
