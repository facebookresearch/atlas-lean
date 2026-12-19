/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.BlindDualPriorityScanCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.BlindDualPriorityScanCalibration

import Mathlib.Tactic
open ScanMix
example : report (1/16) (1/3) (1/2)=17/48 := by norm_num [report]
