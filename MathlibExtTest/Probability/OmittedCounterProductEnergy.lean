/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OmittedCounterProductEnergy
import Mathlib.Tactic

/-! # Quadratic product energies after omitting one counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, frequency moments and sign counters, pp. 75–76. Vadhan studies frequency moments using random sign counters. The weighted pair energies and their inversion by single-counter omissions are proved here. -/

open MathlibExt.Probability.OmittedCounterProductEnergy
namespace OmittedCounterProductEnergyTest
example : energy (fun i j : Bool ↦ if i=j then 0 else 1) (fun _ ↦ 3) Finset.univ=18 := by
  norm_num [energy,Fintype.sum_bool]
end OmittedCounterProductEnergyTest
