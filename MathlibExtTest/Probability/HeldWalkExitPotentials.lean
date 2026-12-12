/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HeldWalkExitPotentials
import Mathlib.Tactic

/-! # Holding times before a walk exits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and transition rows, pp. 35–36. Vadhan describes hitting times and finite transition rows. This Green matrix identity concerns transient occupation before exit rather than stationarity or a spectral rate. -/

open MathlibExt.Probability.HeldWalkExitPotentials
namespace HeldWalkExitPotentialsTest
-- An immediately exiting transient state with progress one quarter holds with probability 3/4.
example : held (0 : Matrix Unit Unit ℝ) (fun _ ↦ 1/4) () ()=3/4 := by
  norm_num [held,Matrix.one_apply,Matrix.diagonal_apply]
end HeldWalkExitPotentialsTest
