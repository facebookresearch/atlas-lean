/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ContractedCubicIncrementRegistration
import Mathlib.Tactic

/-! # Unknown affine key contraction in successive cubic increments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluation words. The real affine key warp and its independently calibrated increment records are derived here. -/

namespace ContractedCubicIncrementRegistrationTest
open MathlibExt.InformationTheory.ContractedCubicIncrementRegistration

example : record 0 1 (1/2) 1 1 0 1 0 2=(10,10) := by norm_num [record]

end ContractedCubicIncrementRegistrationTest
