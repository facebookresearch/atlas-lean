/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BoundedSlopeReportDeletion
import Mathlib.Tactic

/-! # Deleting incompatible readings under a bounded-slope calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, received words and coordinate errors, pp. 132–134. Vadhan counts coordinate errors relative to a received word. Interval-valued readings, monotone calibration and the deletion and prediction criteria are proved here. -/

open MathlibExt.InformationTheory.BoundedSlopeReportDeletion
namespace BoundedSlopeReportDeletionTest
-- Moving up by three at slope cap two allows six; moving back allows no increase.
example : allowance 2 4 1 = 6 ∧ allowance 2 1 4 = 0 := by norm_num [allowance]
end BoundedSlopeReportDeletionTest
