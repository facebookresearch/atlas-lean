/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OddCutFaultReplayCalibration
import Mathlib.Tactic

/-! # Odd pass counts under replayed vertex faults

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, random cuts, pp. 31–32. Vadhan evaluates a cut by random vertex choices. An unreported sign-changing fault and its replay across passes are derived here. -/

namespace OddCutFaultReplayCalibrationTest
open MathlibExt.Combinatorics.OddCutFaultReplayCalibration

example : reads (1/10) (1/5) 2 (1/4)=reads (2/5) (3/10) (-2) (1/4) := by norm_num [reads]

end OddCutFaultReplayCalibrationTest
