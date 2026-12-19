/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FailedVoterOmissionFingerprint
import Mathlib.Tactic

/-! # Reliability identification from optimal omission under a named fault

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent votes, pp. 22–23. Vadhan uses majority voting with independent repetitions. The four-voter omission design, named fault and inverse from its optimum are derived here. -/

namespace FailedVoterOmissionFingerprintTest
open MathlibExt.Probability.FailedVoterOmissionFingerprint

example : guarantee (1/2) (1/2) (1/4) (1/4) (1/4) (1/4)=5/16 := by norm_num [guarantee]

end FailedVoterOmissionFingerprintTest
