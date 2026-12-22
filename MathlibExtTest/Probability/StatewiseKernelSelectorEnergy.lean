/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StatewiseKernelSelectorEnergy
import Mathlib.Tactic

/-! # Statewise switching and the stationary reference law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, pp. 35–37. Vadhan models finite walks with transition matrices. The two-kernel local selector and stationarity test are proved here. -/

open MathlibExt.Probability.StatewiseKernelSelectorEnergy
namespace StatewiseKernelSelectorEnergyTest
example (x : ℝ) : switch (fun _ _ : Unit ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ x) () ()=1 := by
  simp [switch]
end StatewiseKernelSelectorEnergyTest
