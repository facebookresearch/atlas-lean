/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkBridgeCurrentDefects
import Mathlib.Tactic

/-! # Stationarity defects and bridge currents

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–36; §4.1.3, edge expansion, pp. 88–89. Vadhan describes finite walk evolution and edge cuts. The residual certificate here is for a supplied candidate law, and a stationary law need not balance each edge away from bridges. -/

open MathlibExt.Probability.WalkBridgeCurrentDefects
namespace WalkBridgeCurrentDefectsTest
-- A walk always crosses to the other state. An asymmetric proposed law produces a
-- current of one half out of the heavier state and the opposite current in reverse.
private noncomputable def m (b : Bool) : ℝ := if b then 3/4 else 1/4
private def P (i j : Bool) : ℝ := if i=j then 0 else 1
example : current P m true false=1/2 ∧ current P m false true= -(1/2) := by
  norm_num [current,P,m]
end WalkBridgeCurrentDefectsTest
