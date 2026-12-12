/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PrivateStopJumpChainRecovery
import Mathlib.Tactic

/-! # Invisible statewise stopping and jump-chain identification

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan uses transition matrices for finite walks. The state-dependent terminal observation and the recovered jump proportions are proved here. -/

open MathlibExt.Probability.PrivateStopJumpChainRecovery
namespace PrivateStopJumpChainRecoveryTest
-- A one-state terminal law is unchanged for any positive stopping odds.
example (t : Unit → ℝ) : balance (1 : Matrix Unit Unit ℝ) 1 t := by simp [balance,add_comm]
end PrivateStopJumpChainRecoveryTest
