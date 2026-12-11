/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricClockKernelIdentification
import Mathlib.Tactic

/-! # Identification from geometric walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–36. Vadhan evolves walks at fixed times. This statement conditions on a supplied endpoint kernel satisfying a geometric first-step law, not on invertibility of the original chain. -/

open MathlibExt.Probability.GeometricClockKernelIdentification Matrix
namespace GeometricClockKernelIdentificationTest
-- For a deterministic alternating chain and a half-stop clock, even time has mass
-- two thirds and odd time has mass one third. The observed matrix is not the step matrix.
private def P : Matrix Bool Bool ℝ := Matrix.of fun i j ↦ if i=j then 0 else 1
private noncomputable def R : Matrix Bool Bool ℝ := Matrix.of fun i j ↦ if i=j then 2/3 else 1/3
example : firstStep (1/2) P R := by
  unfold firstStep; ext i j
  change R i j=(1/2:ℝ)*(1 : Matrix Bool Bool ℝ) i j+(1-1/2)*(∑ k : Bool,P i k*R k j)
  cases i <;> cases j <;> norm_num [P,R,Matrix.one_apply,Fintype.sum_bool]
end GeometricClockKernelIdentificationTest
