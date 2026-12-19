/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedPhaseWalkReplicas
import Mathlib.Tactic

/-! # Three replica covariances of a shared-phase walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan gives transition matrices for walks. The unknown-floor three-horizon replica covariance calibration is derived here. -/

namespace SharedPhaseWalkReplicasTest
open MathlibExt.Probability.SharedPhaseWalkReplicas

example : scan (1/2) 4 1 = (5,2,13/4) := by norm_num [scan]

end SharedPhaseWalkReplicasTest
