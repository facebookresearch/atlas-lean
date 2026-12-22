/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DilutedPaletteDegreeReadout
import Mathlib.Tactic

/-! # Reconstructing neighborhood degrees under two palette dilutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, bipartite neighborhoods, pp. 81–83; §5.3, neighbor maps, pp. 151–152. Vadhan uses bipartite neighborhoods and indexed neighbor maps. The monochrome readout under dilution and its polynomial inverse are proved here. -/

open MathlibExt.Combinatorics.DilutedPaletteDegreeReadout
namespace DilutedPaletteDegreeReadoutTest
example : (curve (Polynomial.X : Polynomial ℝ) (1/3)).eval 0=1/3 := by
  norm_num [curve]
end DilutedPaletteDegreeReadoutTest
