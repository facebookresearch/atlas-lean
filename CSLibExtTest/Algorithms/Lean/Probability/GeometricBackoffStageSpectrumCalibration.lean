/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.GeometricBackoffStageSpectrumCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.GeometricBackoffStageSpectrumCalibration

import Mathlib.Tactic
open Polynomial BackoffMix
example : reading (X : ℚ[X]) (1/4) (1/2) (1/3) (1/2)=23/63 := by norm_num [reading]
