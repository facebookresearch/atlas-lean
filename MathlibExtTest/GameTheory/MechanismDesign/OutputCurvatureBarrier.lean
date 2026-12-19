/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.OutputCurvatureBarrier
import Mathlib.Tactic

open MathlibExt.GameTheory.OutputCurvatureBarrier

example : gain 1 0 (-2) 4=0 ∧ gain 1 0 3 8<0 := by norm_num [gain]
