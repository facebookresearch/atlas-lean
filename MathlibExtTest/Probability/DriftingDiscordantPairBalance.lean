/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DriftingDiscordantPairBalance
import Mathlib.Tactic

/-! # Orientation of discordant pairs under bias drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, biased coin sources and Definition 6.1, pp. 167–168. Vadhan describes extracting from an unknown iid coin. In this nonidentically distributed setting, unequal within-pair biases can introduce error; the finite stopping and orientation bounds are derived here. -/

open MathlibExt.Probability.DriftingDiscordantPairBalance
namespace DriftingDiscordantPairBalanceTest
-- Two always-discordant pairs do not offset each other: the second is never reached.
-- Reversing the orientation of the first pair suffices to reverse the output.
example : law [(1,0,false),(0,1,false)]=(1,0) ∧ law [(1,0,true),(0,1,false)]=(0,1) := by
  norm_num [law,skipMass]
end DriftingDiscordantPairBalanceTest
