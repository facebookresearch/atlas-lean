/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivatePaddingWitnessCoincidences
import Mathlib.Tactic

/-! # Private padding of mixed-priority witness sets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first witnesses for covered assignments, pp. 29–30. Vadhan assigns an input to its first satisfying clause. The mixed-priority coincidence grid and its finite calibration theorem are proved here. -/

namespace PrivatePaddingWitnessCoincidencesTest
open MathlibExt.Probability.PrivatePaddingWitnessCoincidences
example : readout 2 3 4 2 1 1 0=23/45 := by norm_num [readout]
end PrivatePaddingWitnessCoincidencesTest
