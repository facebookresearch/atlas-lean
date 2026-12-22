/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubledVisitNextRecordKernel
import Mathlib.Tactic

/-! # One and two detection attempts per visit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices of finite walks, pp. 35–37. Vadhan defines a transition matrix and propagates row laws. The two next-record equations and unknown-efficiency inverse are developed here. -/

namespace DoubledVisitNextRecordKernelTest
open MathlibExt.Probability.DoubledVisitNextRecordKernel
example : fits (1 : Matrix Bool Bool ℝ) 1 (fun _ ↦ 1/3) := by simp [fits]
end DoubledVisitNextRecordKernelTest
