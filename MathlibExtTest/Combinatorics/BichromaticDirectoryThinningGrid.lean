/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BichromaticDirectoryThinningGrid
import Mathlib.Tactic

/-! # Two-color occupancy measurements on a thinning grid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, frequency moments, pp. 75–76. Vadhan treats hash addresses and frequency histograms. The colored thinning readout and finite-grid inverse are proved here. -/

open MathlibExt.Combinatorics.BichromaticDirectoryThinningGrid
namespace BichromaticDirectoryThinningGridTest
example : mixed (fun (_ _ : Fin 1) ↦ (4:ℝ)) (1/2) (1/4)=3/2 := by
  norm_num [mixed,Fin.sum_univ_one]
end BichromaticDirectoryThinningGridTest
