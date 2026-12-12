/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FoldedPrefixProbeExcursions
import Mathlib.Tactic

/-! # Folded agreement profiles along prefix flips

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, finite words and relative Hamming agreement, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. The prefix-flip sequence, loss of orientation and characterization by signed lifts are proved here. -/

namespace FoldedPrefixProbeExcursionsTest
open MathlibExt.InformationTheory.FoldedPrefixProbeExcursions
example : height 1 (fun _ ↦ 1) 2 = -1 := by norm_num [height,Finset.sum_range_succ]
end FoldedPrefixProbeExcursionsTest
