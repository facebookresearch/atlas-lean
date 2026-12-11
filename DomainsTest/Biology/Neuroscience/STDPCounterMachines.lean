/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.STDPCounterMachines
import Mathlib.Tactic.NormNum

open STDPCounterMachine

-- Algorithm 1, line 30: a move from 1 to 0 in a two-state machine.
-- Evaluate the signed formula in the integers, not with truncated natural subtraction.
example : 3 * ((2 - 1 : ℤ) - (0 - 1)) + 1 = 7 ∧ (7 : ℤ) > 3 := by decide
example : triggerIndex 1 1 0 = 1 ∧ triggerIndex 1 0 1 = 1 := by decide
example : triggerIndex 4 1 4 = 4 ∧ triggerIndex 4 4 1 = 4 := by decide

-- A subthreshold analog read must not change the state synapse.
example : statePlasticity (1/10) (9/10) (1/10) (3/10) 1 0 0 (3/10) = 3/10 := by
  norm_num [statePlasticity, min_def, max_def]

-- The geometric rule has a hard floor at zero, but no largest encoded counter.
example : counterPlasticity 0 0 1 1 0 = 0 := by norm_num [counterPlasticity, max_def]
example : counterPlasticity (7/8) 1 0 0 1 = 15/16 := by norm_num [counterPlasticity]
example : counterPlasticity (7/8) 0 1 1 0 = 3/4 := by norm_num [counterPlasticity, max_def]
example : counterPlasticity (7/8) 1 1 1 1 = 7/8 := by norm_num [counterPlasticity]
