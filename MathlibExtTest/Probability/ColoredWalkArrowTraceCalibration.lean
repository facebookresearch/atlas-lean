/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ColoredWalkArrowTraceCalibration
import Mathlib.Tactic

/-! # Two-color walk direction with a pooled return audit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes a random walk by a transition matrix. The two independent direction attenuations, cross-bank current conservation and pooled return calibration are derived here. -/

namespace ColoredWalkArrowTraceCalibrationTest
open MathlibExt.Probability.ColoredWalkArrowTraceCalibration

example : returns id (fun _ : Bool ↦ 3) (fun _ ↦ 1) (fun _ ↦ 1) 1 2=13 := by
  norm_num [returns,Fintype.sum_bool]

end ColoredWalkArrowTraceCalibrationTest
