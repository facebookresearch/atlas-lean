/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourTickSpectralNotchWindow
import Mathlib.Tactic

/-! # Four-tick clock with two spectral notches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.3, Theorem 2.54, p. 39. Vadhan uses eigenmodes to analyze symmetric walk matrices. The prescribed-mean clock family and its switching feasibility bound are derived here. -/

namespace FourTickSpectralNotchWindowTest
open MathlibExt.Probability.FourTickSpectralNotchWindow

example : weights (1/2) (3/4) (1/4) 1=1/2 := by norm_num [weights]

end FourTickSpectralNotchWindowTest
