/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BridgePassageMassRecovery
import Mathlib.Tactic

/-! # Two-direction passage inversion at a bridge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and walk transitions, pp. 35–36. Vadhan defines hitting times for walks. The cut balance and inverse formulas for a reversible bridge are proved here. -/

open MathlibExt.Probability.BridgePassageMassRecovery
namespace BridgePassageMassRecoveryTest
-- From false the chain goes directly to true, so the first-step time is one.
example : passage (fun _ j : Bool ↦ if j then 1 else 0) (fun i ↦ if i then 0 else 1) false := by
  norm_num [passage,Fintype.sum_bool]
end BridgePassageMassRecoveryTest
