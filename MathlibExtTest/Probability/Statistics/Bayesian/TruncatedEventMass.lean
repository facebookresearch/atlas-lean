/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Bayesian.TruncatedEventMass
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.Statistics.Bayesian

-- Equal weights on two outcomes. The zero-correction bound is attained on the omitted event.
example : |truncatedEventMass (fun _ : Bool => 1) {true} {false} 0 - 1 / 2| = 1 / 2 := by
  norm_num [truncatedEventMass]

-- Even with the right total tail, an unreported event does not receive the omitted mass.
example : truncatedEventMass (fun _ : Bool => 1) {true} {false} 1 = 0 := by
  norm_num [truncatedEventMass]

-- A nonzero correction changes the retained singleton's probability.
example : truncatedEventMass (fun _ : Bool => 1) {true} {true} 3 = 1 / 4 := by
  norm_num [truncatedEventMass]
