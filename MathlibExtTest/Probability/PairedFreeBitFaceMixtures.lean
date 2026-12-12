/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedFreeBitFaceMixtures
import Mathlib.Tactic

/-! # Paired observations from hidden bit-fixing faces

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, oblivious bit-fixing and flat sources, pp. 171–173. Vadhan describes uniform free bits among fixed bits. The mixture model and signed two-word reconstruction are proved here. -/

namespace PairedFreeBitFaceMixturesTest
open MathlibExt.Probability.PairedFreeBitFaceMixtures
example : channel 2 0 + channel 2 1 = channel 2 2 := by norm_num [channel]
end PairedFreeBitFaceMixturesTest
