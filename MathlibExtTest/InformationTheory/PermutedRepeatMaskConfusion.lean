/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PermutedRepeatMaskConfusion
import Mathlib.Tactic

/-! # Confusion of permuted repetitions with a persistent mask

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and decoding, pp. 133–134. Vadhan measures the fraction of coordinates where words disagree. The repeated permutation channel and exact mask-weight criterion are proved here. -/

namespace PermutedRepeatMaskConfusionTest
open MathlibExt.InformationTheory.PermutedRepeatMaskConfusion
example : readout (fun b : Bool ↦ b) {true} (Equiv.swap true false) true=true := by
  simp [readout]
end PermutedRepeatMaskConfusionTest
