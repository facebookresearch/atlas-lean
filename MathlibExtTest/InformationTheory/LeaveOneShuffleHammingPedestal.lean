/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LeaveOneShuffleHammingPedestal
import Mathlib.Tactic

/-! # Separately shuffled words after named punctures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan compares words at aligned coordinates. Here only a scalar average survives the reshuffling following each puncture. -/

namespace LeaveOneShuffleHammingPedestalTest
open MathlibExt.InformationTheory.LeaveOneShuffleHammingPedestal

example : score 2 1 9 5 0 = 65 ∧ score 2 1 9 5 3 = 121 := by
  norm_num [score]

end LeaveOneShuffleHammingPedestalTest
