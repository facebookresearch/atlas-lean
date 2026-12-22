/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedDriftSquareSumWords
import Mathlib.Tactic

/-! # Three square readings with a common site offset

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by point values. The three-square channel and its simultaneous sign ambiguity are derived here. -/

namespace SharedDriftSquareSumWordsTest
open MathlibExt.InformationTheory.SharedDriftSquareSumWords

example : readout 2 (-3) 7 = readout (-2) 3 7 ∧ readout 2 (-3) 7 ≠ readout 2 3 7 := by
  norm_num [readout]

end SharedDriftSquareSumWordsTest
