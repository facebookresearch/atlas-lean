/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ModularResizeRetentionCount
import Mathlib.Tactic

/-! # Bucket retention under modular resizing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan analyzes collision probabilities of static addresses. This model uses one integer ticket for both moduli, not independent freshly sampled addresses. -/

open MathlibExt.Combinatorics.ModularResizeRetentionCount Finset
namespace ModularResizeRetentionCountTest
-- Resizing four buckets to six has period twelve. Labels 1 and 3 are compatible,
-- meeting at ticket 9, but old label 1 cannot share a ticket with new label 2.
example : cell 4 6 1 3={9} ∧ cell 4 6 1 2=∅ := by decide +kernel
end ModularResizeRetentionCountTest
