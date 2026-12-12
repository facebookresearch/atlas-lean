/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CroppedMixedTicketPairRatios
import Mathlib.Tactic

/-! # Cropped mixed-pair histograms from finite tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan discusses uniform finite sources. The tilted matching-bin ratios and identification under a cropped count origin are derived here. -/

namespace CroppedMixedTicketPairRatiosTest
open MathlibExt.InformationTheory.CroppedMixedTicketPairRatios

example : ratio 12 16 2 1 0 = 35/3 := by norm_num [ratio]

end CroppedMixedTicketPairRatiosTest
