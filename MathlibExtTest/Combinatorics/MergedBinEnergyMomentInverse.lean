/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MergedBinEnergyMomentInverse
import Mathlib.Tactic

/-! # Quadratic load measurements after named bin mergers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan considers dictionary collisions and the second frequency moment. These merged-bin measurements and recovery guarantees are proved here. -/

open MathlibExt.Combinatorics.MergedBinEnergyMomentInverse
namespace MergedBinEnergyMomentInverseTest
example : readout (fun i j : Bool ↦ if i=j then (2:ℝ) else 0) false true=4 := by
  norm_num [readout,Fintype.sum_bool]
end MergedBinEnergyMomentInverseTest
