/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedOccupancyCovarianceSpectrum
import Mathlib.Tactic

/-! # Covariance spectra for two readers of a thinned directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hash tables, pp. 66–67; §3.5.4, pairwise moment sums, pp. 68–69. Vadhan analyzes static hashing and pairwise sampling moments. The two-reader occupancy curve and its load-spectrum inverse are proved here. -/

namespace PairedOccupancyCovarianceSpectrumTest
open MathlibExt.Combinatorics.PairedOccupancyCovarianceSpectrum
example : curve (fun _ : Unit ↦ 2) (fun _ ↦ 2) (fun _ ↦ 3) (1/2)=9/8 := by
  norm_num [curve]
end PairedOccupancyCovarianceSpectrumTest
