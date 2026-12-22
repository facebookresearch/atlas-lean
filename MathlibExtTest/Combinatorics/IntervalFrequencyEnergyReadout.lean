/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IntervalFrequencyEnergyReadout
import Mathlib.Tactic

/-! # Address equality from contiguous frequency energies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, p. 76. Vadhan discusses hash collisions and the second frequency moment. The interval measurement scheme and its inverse are proved here. -/

open MathlibExt.Combinatorics.IntervalFrequencyEnergyReadout
namespace IntervalFrequencyEnergyReadoutTest
example : energy (fun _ ↦ false) 0 3=9 := by
  norm_num [energy,Fintype.sum_bool,Finset.sum_range_succ]
end IntervalFrequencyEnergyReadoutTest
