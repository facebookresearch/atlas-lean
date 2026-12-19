/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrefixCountGapAreaSpectrum
import Mathlib.Tactic

/-! # Prefix-count sampling and cumulative area uncertainty

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average. The deterministic cumulative-count sampling model and its sharp uncertainty are derived here. -/

namespace PrefixCountGapAreaSpectrumTest
open MathlibExt.Probability.PrefixCountGapAreaSpectrum
example : fits [(2,3),(1,1)] 7 := by
  apply ((spectrum _).1 _).mpr; decide
end PrefixCountGapAreaSpectrumTest
