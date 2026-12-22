/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicProjectiveGapWords
import Mathlib.Tactic

/-! # Cyclically unregistered polynomial gap words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluations. The local rotation and scale readout and global cyclic alignment certificate are derived here. -/

namespace CyclicProjectiveGapWordsTest
open MathlibExt.InformationTheory.CyclicProjectiveGapWords

example : dets (1:ℝ) 2 2 (-3)=(-7,7,0) := by norm_num [dets]

end CyclicProjectiveGapWordsTest
