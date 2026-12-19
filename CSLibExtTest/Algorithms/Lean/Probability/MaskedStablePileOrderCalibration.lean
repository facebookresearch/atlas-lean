/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.MaskedStablePileOrderCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.MaskedStablePileOrderCalibration

import Mathlib.Tactic
open PileOdds
example : charge (fun i : Bool => if i then (1/2:ℚ) else 1/3) 6 2 false true=3 := by
  norm_num [charge]
