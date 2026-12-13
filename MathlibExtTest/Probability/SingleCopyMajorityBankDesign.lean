/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleCopyMajorityBankDesign
import Mathlib.Tactic

/-! # Two sample banks with one adverse hidden copy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, averaging samplers, Definition 3.29, p. 71. Vadhan defines samplers through averages of oracle values. The adversarial copy model and its tilt between unequal bank sizes are derived here. -/

namespace SingleCopyMajorityBankDesignTest
open MathlibExt.Probability.SingleCopyMajorityBankDesign

example : safe (fun _ _ : Unit ↦ False) (fun _ : Bool ↦ 1/2) (fun _ ↦ 0) (1/2) := by
  norm_num [safe,Fintype.sum_bool]

end SingleCopyMajorityBankDesignTest
