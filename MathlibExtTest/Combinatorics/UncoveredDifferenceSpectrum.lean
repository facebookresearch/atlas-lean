/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UncoveredDifferenceSpectrum
import Mathlib.Tactic

/-! # Difference histograms from uncovered counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.3, Theorem 3.14 and its translate-cover argument, pp. 56–58. Vadhan covers a Boolean cube by translations. The finite-group second-moment experiment and its inverse histogram are proved here. -/

open MathlibExt.Combinatorics.UncoveredDifferenceSpectrum
namespace UncoveredDifferenceSpectrumTest
-- In the binary group, a one-point gap overlaps itself but not its nonzero translate.
example : overlap ({0} : Finset (ZMod 2)) 0=1 ∧ overlap ({0} : Finset (ZMod 2)) 1=0 := by
  decide +kernel
end UncoveredDifferenceSpectrumTest
