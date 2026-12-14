/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.FirstDetectableDependenceOfResetStateBitSamplers
meta import CSLibExt.Algorithms.Lean.Probability.FirstDetectableDependenceOfResetStateBitSamplers

import Mathlib.Tactic
open ResetDependence Matrix

private def uniform (_ : Fin 2) : ℚ := 1/2
private def perturb : Matrix (Fin 2) (Fin 2) ℚ := !![1/8,0;0,-1/8]

example : ratio uniform perturb [true] = 1 ∧ ratio uniform perturb [false] = 1 ∧
    ratio uniform perturb [true,true] = 65/64 ∧ ratio uniform perturb [true,false] = 63/64 := by
  decide +kernel
