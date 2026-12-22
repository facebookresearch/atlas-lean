/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledHoldingClockSubsetIdentification
import Mathlib.Tactic

/-! # Anonymous dwell times with known start weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks and self-loops, pp. 35–37. Vadhan describes finite walk transitions and self-loops. This pooled holding-time observation and the subset-weight criterion are proved here. -/

open MathlibExt.Probability.PooledHoldingClockSubsetIdentification
namespace PooledHoldingClockSubsetIdentificationTest
example : tail (fun _ : Unit ↦ 1) (fun _ ↦ 1/2) 2=1/4 := by norm_num [tail]
end PooledHoldingClockSubsetIdentificationTest
