/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ForcedRestartSurvivalClockAlias
import Mathlib.Tactic

/-! # Forced restarts versus within-tick replication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, repetition and error reduction, pp. 22–23. Vadhan uses independent repetitions for error reduction. The latent difficulty refresh and the distinction between interventions are derived here. -/

namespace ForcedRestartSurvivalClockAliasTest
open MathlibExt.Probability.ForcedRestartSurvivalClockAlias

example : run (1/4) (3/4) (1/2) (1/4) 2 = (17/64:ℝ) := by norm_num [run]

end ForcedRestartSurvivalClockAliasTest
