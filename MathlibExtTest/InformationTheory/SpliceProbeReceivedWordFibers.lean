/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SpliceProbeReceivedWordFibers
import Mathlib.Tactic

/-! # Received-word recovery with ordered splice probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinatewise agreement and relative Hamming distance, pp. 132–134. Vadhan compares received words with candidate words by coordinate. The integer distance profile, inverse and feasibility criterion are proved here. -/

namespace SpliceProbeReceivedWordFibersTest
open MathlibExt.InformationTheory.SpliceProbeReceivedWordFibers
example : distance 3 1 (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  norm_num [distance,Finset.sum_range_succ]
end SpliceProbeReceivedWordFibersTest
