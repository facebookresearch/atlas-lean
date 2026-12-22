/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourLinkHybridPeakEnvelope
import Mathlib.Tactic

/-! # Peak excess in a returning four-link hybrid

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3, hybrid argument, p. 226. Vadhan telescopes differences along a hybrid sequence. The squared-increment budget and extremal intermediate peak are derived here. -/

namespace FourLinkHybridPeakEnvelopeTest
open MathlibExt.Probability.FourLinkHybridPeakEnvelope

example : energy 1 2 1=4 ∧ energy 2 1 1=6 := by norm_num [energy]

end FourLinkHybridPeakEnvelopeTest
