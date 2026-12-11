/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LastWriterHashResidency
import Mathlib.Tactic

/-! # Residency under direct-mapped overwrites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan requires injectivity for an exact static dictionary. This lossy last-writer variant looks up a random target after the writes, using a full independent-address law rather than just a pairwise collision bound. -/

open MathlibExt.Probability.LastWriterHashResidency Finset
namespace LastWriterHashResidencyTest
-- Two later uniform writes both miss the target's fair bucket with probability 1/4.
-- The very last written key cannot yet have been overwritten.
example : survive (fun _ : Bool ↦ 1/2) 2=1/4 ∧ survive (fun _ : Bool ↦ 1/2) 0=1 := by
  norm_num [survive,Fintype.sum_bool]
end LastWriterHashResidencyTest
