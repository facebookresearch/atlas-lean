/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourOddMajorityMixtureReads
import Mathlib.Tactic

/-! # Small odd majorities in an opposed two-bias mixture

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, majority amplification, pp. 22–23. Vadhan discusses amplification by repeated votes. The four-panel reconstruction for a shared latent population draw is derived here. -/

namespace FourOddMajorityMixtureReadsTest
open MathlibExt.Probability.FourOddMajorityMixtureReads

example : (panels (1/2)).2.1 = 11/16 := by norm_num [panels]

end FourOddMajorityMixtureReadsTest
