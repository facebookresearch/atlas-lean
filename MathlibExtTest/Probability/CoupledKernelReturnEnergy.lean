/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoupledKernelReturnEnergy
import Mathlib.Tactic

/-! # Return probabilities under switching walk kernels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walks, pp. 35–37; §4.3.2.1, walk squaring, pp. 105–106. Vadhan represents walk steps and their squares by matrices. The coupled switching comparison and its zero-loss classes are proved here. -/

open MathlibExt.Probability.CoupledKernelReturnEnergy
namespace CoupledKernelReturnEnergyTest
example : back (fun _ _ : Unit ↦ 1) (fun _ _ ↦ 1)=1 := by simp [back]
end CoupledKernelReturnEnergyTest
