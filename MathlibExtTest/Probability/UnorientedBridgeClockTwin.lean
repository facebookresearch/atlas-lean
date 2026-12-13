/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnorientedBridgeClockTwin
import Mathlib.Tactic

/-! # Unoriented passage clocks along a path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes random-walk transitions. The delayed unordered bridge readout and one-site ambiguity criterion are derived here. -/

namespace UnorientedBridgeClockTwinTest
open MathlibExt.Probability.UnorientedBridgeClockTwin

example : clock 2 (1/4) (1/3)=clock 2 (1/4) (2/3) := by norm_num [clock]

end UnorientedBridgeClockTwinTest
