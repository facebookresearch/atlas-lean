/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FixedTotalThresholdBlockProfiles
import Mathlib.Tactic

/-! # Attainable threshold-block profiles with a fixed total

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, majority amplification, pp. 22–23; §3.6, Problem 3.6(4), pp. 75–76. Vadhan discusses repeated votes and amplified estimation. The fixed-total combinatorial feasibility result for threshold blocks is proved here. -/

open MathlibExt.Combinatorics.FixedTotalThresholdBlockProfiles
namespace FixedTotalThresholdBlockProfilesTest
-- One marked slot in each two-slot block fails both two-vote thresholds.
example : passing (fun _ : Bool ↦ 2) (fun _ ↦ 2) (fun _ ↦ {0})=∅ := by decide
end FixedTotalThresholdBlockProfilesTest
